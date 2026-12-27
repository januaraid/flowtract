import Flowtract.GoogleSql.Core.Checked
import Flowtract.GoogleSql.Core.Several
/-!
# Flowtract.GoogleSql.Core.Merge.Branched — the statements of a script with branches and loops, step by step

* `Closure.Steps.opened`, `Closure.Steps.skipped` — the statements of a branch that is taken and of one that is not;
* `Rel.exists_rows` — the value of `EXISTS (…)`, as in `IF EXISTS (…) THEN`;
* `Closure.Steps.created`, `Closure.Steps.constant` — a table made without rows, and a variable given a constant.

意味: 分岐と繰り返しのあるスクリプトの文を、1 つずつ進める補題。
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 最初の `k` 個のノードから、条件（`IF` の中の文に付くもの）を除いたパイプライン。 -/
def Closure.ungated : Nat → Closure → Closure
  | k + 1, (n, .result q cols) :: rest => (n, .result q { cols with gate := none }) :: Closure.ungated k rest
  | _, nodes => nodes

/-- 意味: 最初の `k` 個のノードがどれも、`flag` という条件を持ち、`flag` 自身を書き換えないこと。計算で決まる。 -/
def Closure.gatedBy (flag : String) : Nat → Closure → Bool
  | 0, _ => true
  | k + 1, (n, .result _ cols) :: rest => (cols.gate.any (·.flag == flag)) && n != flag && Closure.gatedBy flag k rest
  | _, _ => false

/-- **The statements of a branch that is taken, as statements without a condition.** The lemmas for a MERGE, an INSERT or the check of a declared key speak about nodes without a condition; this is what makes them usable inside an IF.

題名: 条件が成り立つなら、`IF` の中の文は、条件の無い文と同じに進む

`IF` の中の MERGE、INSERT、宣言されたキーの確認に、条件の無い文のための補題（`Merge.unique_key`、`Merge.append_step`、`Closure.Steps.primaryKey` など）を使う前に、この補題で条件を除く。

変数:
* `k` — 条件を除くノードの数。MERGE は 3 つ、INSERT は 1 つ、キーの確認は 2 つ
* `flag` — 条件のテーブル
* `ho` — 条件が成り立つこと。条件のテーブルが、TRUE の 1 行であること
* `h` — 条件を除いたノードについての、残りの証明
* `hk` — その `k` 個が、どれもこの条件を持つこと。具体的なパイプラインでは `by decide` -/
theorem Closure.Steps.opened {E : RunWorld} {inv : Database → Prop} {vs : Views} {flag : String} : ∀ (k : Nat) {D : Decls} {nodes : Closure} {db : Database},
    db flag = some [[some (.bool true)]] → Closure.Steps E inv D vs (Closure.ungated k nodes) db →
    (Closure.gatedBy flag k nodes = true) → Closure.Steps E inv D vs nodes db
  | 0, _, nodes, _, _, h, _ => by cases nodes with | nil => exact h | cons => exact h
  | k + 1, D, (n, .result q ⟨ts, b, some g⟩) :: rest, db, ho, h, hk => by
    simp only [Closure.gatedBy, Option.any_some, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hk
    obtain ⟨⟨rfl, hn⟩, hk⟩ := hk
    have : g.open db = true := decide_eq_true ho
    unfold Closure.ungated at h
    unfold Closure.Steps at h ⊢
    intro ch
    simp only [Delivery.pick, this, ↓reduceIte] at h ⊢
    exact ⟨(h ch).1, fun he t ht => Closure.Steps.opened k (by rw [Database.set]; simp [hn.symm, ho]) (by cases b <;> exact (h ch).2 he t ht) hk⟩

/-- 題名: 条件が成り立つなら、`IF` の中の文は、条件の無い文と同じに進む（配列か FLOAT64 の列があるパイプライン）

変数: `Closure.Steps.opened` と同じ -/
theorem Closure.StoredSteps.opened {E : RunWorld} {inv : Database → Prop} {vs : Views} {flag : String} : ∀ (k : Nat) {D : Decls} {nodes : Closure} {db : Database},
    db flag = some [[some (.bool true)]] → Closure.StoredSteps E inv D vs (Closure.ungated k nodes) db →
    (Closure.gatedBy flag k nodes = true) → Closure.StoredSteps E inv D vs nodes db
  | 0, _, nodes, _, _, h, _ => by cases nodes with | nil => exact h | cons => exact h
  | k + 1, D, (n, .result q ⟨ts, b, some g⟩) :: rest, db, ho, h, hk => by
    simp only [Closure.gatedBy, Option.any_some, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hk
    obtain ⟨⟨rfl, hn⟩, hk⟩ := hk
    have : g.open db = true := decide_eq_true ho
    unfold Closure.ungated at h
    unfold Closure.StoredSteps at h ⊢
    intro ch
    simp only [Delivery.pick, this, ↓reduceIte] at h ⊢
    refine ⟨(h ch).1, fun he => ⟨?_, fun t ht => Closure.StoredSteps.opened k (by rw [Database.set]; simp [hn.symm, ho]) ?_ hk⟩⟩
    · cases b <;> exact ((h ch).2 he).1
    · cases b <;> exact ((h ch).2 he).2 t ht

/-- 題名: 条件が成り立たないなら、`IF` の中の文は、前の行をそのまま残す

変数:
* `g` — 文の条件。`flag` は条件のテーブル、`before` は文の直前の版
* `rows` — 直前の版の行。直前の版が無ければ、空
* `ho` — 条件が成り立たないこと
* `hr` — 直前の版の行が `rows` であること
* `next` — 残りの証明 -/
theorem Closure.Steps.skipped {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {n : String} {q : Rel} {ts : List SqlType} {b : Bool} {g : Gate}
    {rest : Closure} {db : Database} {rows : Table} (ho : db g.flag ≠ some [[some (.bool true)]]) (hr : g.before.elim (some []) db = some rows)
    (next : ∀ t, rows.Perm t → Closure.Steps E inv (D.left n ⟨ts, b, some g⟩) vs rest (db.set n t)) :
    Closure.Steps E inv D vs ((n, .result q ⟨ts, b, some g⟩) :: rest) db :=
  .gated _ hr (fun h => absurd h ho) fun t h => h.elim (fun h => absurd h.1 ho) fun h => next t h.2

/-- 題名: `EXISTS (q)` の値は、`q` の結果に行があるかどうかである

変数:
* `q` — EXISTS の中の問い合わせ
* `h` — 計算が失敗しないこと -/
theorem Rel.exists_rows {w : World} {db : Database} {ch : Choice} {s : Site} {q : Rel} (h : ((Rel.apply .exists 0 q (.values [] [[]])).den w db ch s (Row.full [])).errs = []) :
    ∃ ch' s', (q.den w db ch' s' (Row.full [])).errs = [] ∧ ((Rel.apply .exists 0 q (.values [] [[]])).den w db ch s (Row.full [])).rows =
      [[some (.bool !(q.den w db ch' s' (Row.full [])).rows.isEmpty)]] := by
  obtain ⟨-, h2, r2⟩ := Rel.apply_rows (o := []) h
  have h3 := h2 ([], 0) List.mem_cons_self
  have he : (q.den w db (ch.kid (0 + 1 + 1)) ((s.at 1).at (0 + 1)) (Row.full [])).errs = [] := by
    unfold Den.subVal at h3; split at h3 <;> exact h3
  have hg := q.den_good w db (ch.kid (0 + 1 + 1)) ((s.at 1).at (0 + 1)) [] he
  have hv : (Den.subVal .exists (q.den w db (ch.kid (0 + 1 + 1)) ((s.at 1).at (0 + 1)) (Row.full []))).val =
      some (.bool !(q.den w db (ch.kid (0 + 1 + 1)) ((s.at 1).at (0 + 1)) (Row.full [])).rows.isEmpty) := by
    unfold Den.subVal; rw [hg]; rfl
  exact ⟨_, _, he, r2.trans (congrArg (fun v => [[v]]) hv)⟩

/-- 題名: 列だけを書いた CREATE TABLE は、空のテーブルを作って次へ進む

変数:
* `n` — 作るテーブル
* `h` — 残りの証明
* `hp`、`hq` — 生成される計画の形。具体的なパイプラインでは計算で決まる -/
theorem Closure.Steps.created {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {n : String} {q p : Rel} {ts : List SqlType} {b : Bool}
    {rest : Closure} {db : Database} (h : Closure.Steps E inv (D.left n ⟨ts, b, none⟩) vs rest (db.set n []))
    (hp : (vs.plan q).push [] = .filter (.conn false [.lit .bool (some (.bool false))]) p := by rfl) (hq : p.quiet = true := by rfl) :
    Closure.Steps E inv D vs ((n, .result q ⟨ts, b, none⟩) :: rest) db := by
  refine .table (.filter (.conn false [.lit .bool (some (.bool false))]) p) (fun ch => ⟨⟨p.quiet_risks hq _ _ _, exprsSafe_static rfl⟩, fun he t ht => ?_⟩) hp
  obtain ⟨-, r⟩ := Rel.filter_rows (o := []) he
  obtain rfl : t = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx =>
    Bool.false_ne_true (List.mem_filter.1 (r ▸ ht.mem_iff.2 hx)).2
  exact h

/-- 題名: 定数を変数に入れる文は、その値の 1 行を作って次へ進む

`FOR` の 1 回分の変数も、この形である。

変数:
* `n` — 変数
* `v` — 入れる値
* `h` — 残りの証明
* `hp` — 生成される計画の形。具体的なパイプラインでは計算で決まる -/
theorem Closure.Steps.constant {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {n : String} {q : Rel} {t : SqlType} {v : Value} {ts : List SqlType} {b : Bool}
    {rest : Closure} {db : Database} (h : Closure.Steps E inv (D.left n ⟨ts, b, none⟩) vs rest (db.set n [[v]]))
    (hp : (vs.plan q).push [] = .project [.col 0] (.project [.lit t v] (.values [] [[]])) := by rfl) :
    Closure.Steps E inv D vs ((n, .result q ⟨ts, b, none⟩) :: rest) db := by
  refine .table (.project [.col 0] (.project [.lit t v] (.values [] [[]]))) (fun ch => ⟨⟨⟨trivial, exprsSafe_static rfl⟩, exprsSafe_static rfl⟩, fun he u hu => ?_⟩) hp
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) he
  obtain ⟨-, r2⟩ := Rel.project_rows (o := []) h1
  rw [r1, r2] at hu
  obtain rfl : u = [[v]] := List.perm_singleton.1 hu.symm
  exact h

end Flowtract.GoogleSql.Core
