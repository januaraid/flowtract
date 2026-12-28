import Flowtract.Schema
import Flowtract.GoogleSql.Tree.Script.Fading

/-!
# Flowtract.GoogleSql.Tree.Script.Lossy — what the conversion writes for tables that lose rows by age

BigQuery deletes the rows of a partition when it is older than the expiration of the table. When exactly is not known, and no statement of a
script says it. So the model allows the loss of **every row that can be old enough** (`Fading.May`) at **any** time after a write:

* `Stmt.lossy` and `Dml.lossy` write into a statement that each scan of such a table can lack any of these rows, each scan others (`losses`). The
  table of the node itself is among them where a statement of its script reads it. `Stmt.losses_ev` and `Dml.losses_ev` say that this covers every such run.
* `Stmt.loseRows` lets the result of the one query of a node lack them.
* `planOf` (`Script/Plan.lean`) writes into the script of the node that makes or changes such a table, after each statement, a DELETE that may remove any of them
  (`Target.loseRows`). Two statements that only read the table can meet different rows as well, so the DELETE stands between them too. The last
  statement that writes the table is then such a DELETE: the table a run leaves can lack these rows.

Which rows: `Fading.of`, from the declared partitioning and its expiration (`Schema.Expiry`); every row if one of them is not understood.

**Trusted**: that an expiration removes rows and changes nothing else; that a statement has read its rows within 24 hours after it began; and that a
statement that changes rows (UPDATE, DELETE, MERGE) still finds in its target every row
that a query inside it reads there. The target of such a statement is not a scan, and it is not rewritten: the rows it lacks are those the DELETE
before it removed, and a query inside the statement finds some of the rest, never a row that the target lacks.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each World TimePart)
open Build

/-- 意味: 分割の単位。 -/
def unitPart : Schema.PartitionUnit → TimePart
  | .hour => .hour
  | .day => .day
  | .month => .month
  | .year => .year

/-- **The rows of a table that its declaration lets go.** The column is found by its name, without regard to letter case.

意味: 名前 `n`、列 `cols` のテーブルの、期限 `e` で消えうる行。消えなければ「なし」。分割の列が無いか、日付か時刻の列でないか、日付の列を時で分けると
書かれていれば、どの行も消えうるとする（`Fading` の分割と期限が「なし」）。 -/
def Fading.of (n : String) (cols : List (String × Ty)) (e : Schema.Expiry) : Option Fading :=
  let places := (cols.zipIdx.filter fun c => c.1.2.sql?.isSome).map (·.2)
  match e with
  | .never => none
  | .anyRow => some ⟨n, places, none⟩
  | .partitions c u ms => some ⟨n, places,
      (cols.zipIdx.find? fun x => Schema.nameKey x.1.1 == Schema.nameKey c && !(u == .hour && x.1.2 == .simple "DATE")).map
        fun x => ⟨x.1.1, x.2, x.1.2, unitPart u, ms * 1000⟩⟩

/-- 題名: 期限の無いテーブルの行は消えない

変数:
* `n` — テーブルの名前
* `cols` — 列の名前と型 -/
theorem Fading.of_never (n : String) (cols : List (String × Ty)) : Fading.of n cols .never = none := rfl

/-- The functions of `Aging.cond`, as the conversion writes them. The calls that are read from the analyzer's answer have the signature it names, these have none. -/
def lossCalls : List Fn := ["timestamp_add", "date"].map (fun n => { builtin n with safe := true }) ++
  ["if", "$less_or_equal", "$less", "datetime", "datetime_trunc", "current_timestamp", "rand"].map builtin

mutual
/-- 意味: 定数と、列と、消えうる行の条件（`Fading.test`）に使う関数の呼び出しだけからできた式。 -/
def Expr.lossOnly : Expr → Bool
  | .lit .. | .col .. => true
  | .call f _ as => lossCalls.contains f && Expr.lossOnlys as
  | _ => false
def Expr.lossOnlys : List Expr → Bool
  | [] => true
  | a :: as => a.lossOnly && Expr.lossOnlys as
end

/-- **A statement that Flowtract added for rows that an expiration can take**, told from what the author wrote by the functions of its condition (`lossCalls`).

意味: 文が、消えうる行のどれを消してもよいと Flowtract が書き加えた DELETE（`Target.loseRows`）の翻訳であること。著者の文では、関数の呼び出しに解析器のシグネチャがあるので、当たらない。 -/
def Stmt.isLoss (s : Stmt) : Bool :=
  match s.scan with
  | .filter _ (.project _ [(_, .call f t as)] (.table ..)) _ => (Expr.call f t as).lossOnly
  | _ => false

namespace Fading

/-- 意味: 行 `r` が期限で消えていてよいこと。`cols` は、テーブルの列を順に持つ、行の列。 -/
def Gone (f : Fading) (cols : List Col) (now : Int) (r : Asn) : Prop :=
  ∀ a c, f.rule = some a → cols[a.at]? = some c → ∀ v, r c.id = some v → a.stays now v = false

/-- 意味: 行 `r` が、分割の列に値（NULL でもよい）を持つこと。 -/
def Shown (f : Fading) (cols : List Col) (r : Asn) : Prop :=
  ∀ a c, f.rule = some a → cols[a.at]? = some c → (r c.id).isSome = true

/-- 意味: 期限で消えてはならない行では `b`、ほかの行では TRUE か FALSE のどちらにもなりうる条件。 -/
def test (f : Fading) (cols : List Col) (b : Bool) : Expr :=
  match f.rule.bind fun a => cols[a.at]?.map (a, ·) with
  | some (a, c) => a.cond c b
  | none => coin

end Fading

section
variable (es : List Fading)

/-- 意味: 問い合わせ文の中の、`es` のテーブルを読む走査のそれぞれを、消えうる行が欠けていてもよいものに替えたもの。`es` が空なら、同じ文。 -/
def Stmt.lossy (s : Stmt) : Stmt := if es.isEmpty then s else s.rename (losses es)

/-- 意味: `Stmt.lossy` を、行を変える文の式と走査に行ったもの。 -/
def Dml.lossy (d : Dml) : Dml := if es.isEmpty then d else d.rename (losses es)

/-- No case for the rest: a new kind of statement has to say here what it reads, in `Command.leaves` what it leaves, and in `Command.outside` what it
writes outside the script.

意味: `Stmt.lossy` を、スクリプトの文に行ったもの。条件の付いた文では、条件を付けた元の文に行う。文が書くテーブルと、行を変える文の対象は、替えない。 -/
def Command.lossy : Command → Command
  | .dml t d => .dml t (d.lossy es)
  | .create n m p q => .create n m p (q.lossy es)
  | .set ns q => .set ns (q.lossy es)
  | .assert q => .assert (q.lossy es)
  | .query b q => .query b (q.lossy es)
  | .empty n m p cs => .empty n m p cs
  | .drop n q => .drop n q
  | .gated f c => .gated f c.lossy
end

/-- 意味: 走査の結果から、消えうる行が欠けていてもよいもの。`cols` は、テーブルの列を順に持つ、結果の列。 -/
def Scan.loseRows (f : Fading) (cols : List Col) (s : Scan) : Scan := .filter ⟨s.head.all, false, []⟩ s (f.test cols true)

/-- 意味: 問い合わせ文の結果から作るテーブルに期限 `e` があるとき、消えうる行が欠けていてもよいもの。出力の列は変わらない。期限が無ければ、同じ文。 -/
def Stmt.loseRows (e : Schema.Expiry) (s : Stmt) : Stmt :=
  match Fading.of "" (s.output.map fun c => (c.1, c.2.type)) e with
  | none => s
  | some f => { s with scan := s.scan.loseRows f (s.output.map (·.2)) }

/-- 意味: テーブルの列と期限 `e` から、消えうる行。 -/
def Target.fading (e : Schema.Expiry) (t : Target) : Option Fading := Fading.of t.name (t.cols.map fun c => (c.name, c.type)) e

/-- 意味: テーブルから、消えうる行のどれを消してもよい DELETE の文。 -/
def Target.loseRows (t : Target) (f : Fading) : Command := .dml t (.delete (f.test t.cols false))

theorem Fading.test_lossOnly (f : Fading) (cols : List Col) (b : Bool) : ∃ g t as, f.test cols b = .call g t as ∧ (Expr.call g t as).lossOnly = true := by
  unfold Fading.test
  split
  · exact ⟨_, _, _, rfl, rfl⟩
  · exact ⟨_, _, _, rfl, rfl⟩

/-- 題名: 期限のために書き加えた DELETE の翻訳は、そのような文だと見分けられる

変数:
* `t`、`f` — テーブルと、その消えうる行
* `next` — 文の後のテーブルの名前 -/
theorem Target.loseRows_isLoss (t : Target) (f : Fading) (next : String) : ∀ x ∈ Dml.nodes next t (.delete (f.test t.cols false)), x.stmt.isLoss = true := by
  intro x hx
  cases List.mem_singleton.1 hx
  obtain ⟨g, u, as, e, h⟩ := f.test_lossOnly t.cols false
  rw [e]; exact h

/-- No case for the rest: a new kind of statement has to say here what it leaves, and in `Command.lossy` what it reads.

意味: 文の後の、テーブル `n` とその列。無ければ「なし」。`before` は、文の前のもの。IF NOT EXISTS の付いた CREATE TABLE は、前からあるテーブルを
変えない。 -/
def Command.leaves (n : String) (before : Option Target) : Command → Option Target
  | .dml t _ => if t.name = n then some t else before
  | .create m mode _ q =>
    if m = n then (if mode = .keep && before.isSome then before else some ⟨n, fresh 1 (q.output.map fun c => { c.2 with name := c.1 }), []⟩) else before
  | .empty m mode _ cs => if m = n then (if mode = .keep && before.isSome then before else some ⟨n, fresh 1 cs, []⟩) else before
  | .drop m _ => if m = n then none else before
  | .set .. | .assert _ | .query .. => before
  | .gated _ c => c.leaves n before

/-! ## What the parts mean -/

/-- 題名: 期限で行が消えるテーブルが無ければ、問い合わせ文は変わらない

変数:
* `s` — 問い合わせ文 -/
theorem Stmt.lossy_nil (s : Stmt) : s.lossy [] = s := rfl

theorem Command.lossy_nil (c : Command) : c.lossy [] = c := by
  induction c with
  | gated f c ih => exact congrArg (Command.gated f) ih
  | _ => rfl

theorem Lost.tagged {α : Type} {may : α → Prop} {t t' : List α} (h : Lost may t t') :
    ∃ u : List (α × Bool), t = u.map (·.1) ∧ ((u.filter (·.2)).map (·.1)).Perm t' ∧ ∀ p ∈ u, p.2 = false → may p.1 := by
  obtain ⟨gone, h1, h2⟩ := h
  obtain ⟨u, h3, h4⟩ := perm_image (f := Prod.fst) h1 (t'.map (·, true) ++ gone.map (·, false)) (by simp [Function.comp_def])
  refine ⟨u, h4, ?_, fun p hp hf => ?_⟩
  · refine ((h3.filter (·.2)).map (·.1)).trans (.of_eq ?_)
    rw [List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil, List.map_map]
    · exact List.map_id _
    · simp
    · simp
  · rcases List.mem_append.1 (h3.mem_iff.1 hp) with h | h
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 h; cases hf
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h; exact h2 a ha

section
variable {D : Decls} {w : World} {node : String} {x : Ctx} {o : Asn} {f : Fading} {cols : List Col}

theorem Fading.test_ev (hD : Aging.Free D) {r : Asn} (hr : f.Shown cols r) {b : Bool} {res : Except Err Value} :
    Expr.Ev (meaning D w node) x o r (f.test cols b) res ↔ ∃ d, res = .ok (some (.bool d)) ∧ (d ≠ b → f.Gone cols w.env.now r) := by
  unfold Fading.test
  split
  · rename_i a c h
    obtain ⟨a', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c', h3, h4⟩ := Option.map_eq_some_iff.1 h2
    cases h4
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hr a c h1 h3)
    rw [Aging.cond_ev hD (rule_some h1).1 hv]
    refine exists_congr fun d => and_congr_right fun _ => ⟨fun h5 hd a' c' e1 e2 u hu => ?_, fun h5 h6 => ?_⟩
    · rw [h1] at e1; cases e1
      rw [h3] at e2; cases e2
      rw [hv] at hu; cases hu
      cases h7 : a.stays w.env.now v with
      | false => rfl
      | true => exact absurd (h5 h7) hd
    · apply Classical.byContradiction
      intro hd
      rw [h5 hd a c h1 h3 v hv] at h6; cases h6
  · rename_i h
    have any : f.Gone cols w.env.now r := fun a c e1 e2 => by rw [e1, Option.bind_some, e2] at h; cases h
    rw [coin_ev (hD "$less" (by decide)) (hD "rand" (by decide))]
    constructor
    · rintro (h | h)
      · exact ⟨true, h, fun _ => any⟩
      · exact ⟨false, h, fun _ => any⟩
    · rintro ⟨d, h, -⟩
      cases d
      · exact .inr h
      · exact .inl h

/-- 題名: 期限の付いたテーブルを作る問い合わせの結果として許される行は、もとの結果の行から、消えていてよい行のいくつかを除いたものである

順序に意味は無い。プロジェクトが、比較や時刻の計算の名前で外部の処理を宣言していないことを仮定する。宣言していれば、変換が断る。

変数:
* `D` — 解析木の宣言
* `w` — 実行の間に決まる値
* `node` — ノードの名前。例: `p.mart.sales`
* `x` — 読めるテーブル
* `o` — 外側の問い合わせの行
* `f` — 行が期限で消えるテーブル
* `cols` — テーブルの列を順に持つ、結果の列
* `s` — もとの走査
* `rows` — 行の並び
* `all` — もとの走査に許される行の並び
* `kept` — そのうち残った行 -/
theorem Scan.loseRows_ok (hD : Aging.Free D) {s : Scan} (hs : ∀ all, Scan.Ev (meaning D w node) x o s (.ok all) → ∀ r ∈ all, f.Shown cols r) {rows : List Asn} :
    Scan.Ev (meaning D w node) x o (s.loseRows f cols) (.ok rows) ↔
      ∃ all kept, Scan.Ev (meaning D w node) x o s (.ok all) ∧ Lost (f.Gone cols w.env.now) all kept ∧ Delivered ⟨s.head.all, false, []⟩ kept rows := by
  unfold Scan.loseRows
  constructor
  · intro h
    cases h with
    | filter h1 h2 h3 =>
      refine ⟨_, _, h1, ?_, h3⟩
      have hs := hs _ h1
      clear h1 h3
      rename_i l k
      induction l generalizing k with
      | nil => cases h2; exact ⟨[], .refl _, nofun⟩
      | cons r l ih =>
        cases h2 with
        | yes _ h2 =>
          obtain ⟨g, a1, a2⟩ := ih h2 fun r hr => hs r (.tail _ hr)
          exact ⟨g, a1.cons r, a2⟩
        | no h1 h2 h3 =>
          obtain ⟨g, a1, a2⟩ := ih h3 fun r hr => hs r (.tail _ hr)
          obtain ⟨d, e1, e2⟩ := (Fading.test_ev hD (hs r (.head _))).1 h1
          cases e1
          refine ⟨r :: g, (a1.cons r).trans List.perm_middle.symm, fun q hq => ?_⟩
          rcases List.mem_cons.1 hq with rfl | hq
          · exact e2 fun e => h2 (by rw [e])
          · exact a2 q hq
  · rintro ⟨all, kept, h1, h2, h3⟩
    have hs := hs _ h1
    obtain ⟨u, rfl, a2, a3⟩ := h2.tagged
    have key : Keep.Ev (meaning D w node) x o (some (f.test cols true)) (u.map (·.1)) (.ok ((u.filter (·.2)).map (·.1))) := by
      clear h1 h3 a2 h2
      induction u with
      | nil => exact .nil
      | cons p u ih =>
        have ih := ih (fun r hr => hs r (.tail _ hr)) fun p hp => a3 p (.tail _ hp)
        obtain ⟨r, d⟩ := p
        have hr := hs r (.head _)
        cases d with
        | true => exact .yes ((Fading.test_ev hD hr).2 ⟨true, rfl, fun h => absurd rfl h⟩) ih
        | false => exact .no ((Fading.test_ev hD hr).2 ⟨false, rfl, fun _ => a3 _ (.head _) rfl⟩) (by simp) ih
    refine .filter h1 key ?_
    unfold Delivered at h3 ⊢
    exact h3.trans (a2.symm.map _)

/-- 題名: スクリプトの文の間に挟む DELETE は、テーブルの、消えていてよい行のどれを消した結果も許す

プロジェクトが、比較や時刻の計算の名前で外部の処理を宣言していないことを仮定する。宣言していれば、変換が断る。

変数:
* `D` — 解析木の宣言
* `w` — 実行の間に決まる値
* `node` — ノードの名前。例: `p.mart.events`
* `x` — 読めるテーブル
* `f` — 行が期限で消えるテーブル
* `t` — そのテーブル。例: `p.mart.events`
* `ts` — 文の前の行
* `ks` — 消えずに残る行
* `kept` — その行の、列の値の並び
* `rows` — 文の後の行 -/
theorem Target.lose_some (hD : Aging.Free D) {t : Target} {ts ks : List Asn} {kept rows : List (List Value)}
    (hr : Scan.Ev (meaning D w node) x .empty t.scan (.ok ts)) (ht : ∀ r ∈ ts, f.Shown t.cols r) (hs : Lost (f.Gone t.cols w.env.now) ts ks)
    (hk : Each (fun r v => r.vals t.ids = some v) ks kept) (hp : rows.Perm kept) :
    Dml.Ev (meaning D w node) x t (.delete (f.test t.cols false)) (.ok rows) := by
  obtain ⟨u, rfl, a2, a3⟩ := hs.tagged
  have e1 : Each (fun r v => Expr.Ev (meaning D w node) x .empty r (f.test t.cols false) (.ok v)) (u.map (·.1)) (u.map fun p => some (.bool (!p.2))) := by
    clear hr a2 hs
    induction u with
    | nil => trivial
    | cons p u ih =>
      refine ⟨(Fading.test_ev hD (ht _ (.head _))).2 ⟨!p.2, rfl, fun h => a3 p (.head _) ?_⟩, ih (fun r hr => ht r (.tail _ hr)) fun p hp => a3 p (.tail _ hp)⟩
      cases h2 : p.2 with
      | false => rfl
      | true => rw [h2] at h; exact absurd rfl h
  have e2 : (((u.map (·.1)).zip (u.map fun p => (some (.bool (!p.2)) : Value))).filter (·.2 ≠ some (.bool true))).map (·.1) = (u.filter (·.2)).map (·.1) := by
    clear hr a2 hs ht a3 e1
    induction u with
    | nil => rfl
    | cons p u ih => obtain ⟨r, d⟩ := p; cases d <;> simpa using ih
  obtain ⟨kept', b2, b1⟩ := Each.perm a2.symm hk
  exact .delete hr e1 (e2 ▸ b1) (hp.trans b2)
end

end Flowtract.GoogleSql.Tree
