import Flowtract.GoogleSql.Tree.ReadPlaces
import Flowtract.Translate.Followed

/-!
# Flowtract.Translate.ReadThrough — a delivered translation reads no table without the filter it demands

`GoogleSql.Tree.Scan.openReads_places` is about one query. Here it is taken to the statements of a script, through the views of the project, and to a delivered translation: wherever a statement reads a table whose settings demand a
partition filter, at whatever depth and through however many views, a condition above the read filters the partitioning column, or the read is not computed (`step_reads_filtered`).
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 文が計算する、いちばん外の式と問い合わせ。COPY と CLONE の元は、問い合わせとして読まないので、除く。 -/
def Command.parts : Command → List Fragment
  | .dml _ .truncate | .empty .. | .drop .. => []
  | .dml _ (.insert ss) => ss.flatMap fun s => .scan s.1 :: s.2.map .expr
  | .dml _ (.update e sets) => .expr e :: (sets.filterMap id).map .expr
  | .dml _ (.delete e) => [.expr e]
  | .dml _ (.merge s e cs) => .scan s :: .expr e :: cs.flatMap fun c => .expr c.cond :: (c.act.getD []).map .expr
  | .create _ _ _ q | .set _ q | .assert q | .query _ q => if q.scan.isCopy then [] else [.scan q.scan]
  | .gated _ c => c.parts

/-- 意味: 文が、名前 `n` のテーブルかビュー（その列は `g`）を、`l` の下で読むこと。どの深さの読み取りも入る。 -/
def Command.ReadsAt (n : String) (g : Head) (c : Command) (l : List Layer) : Prop := ∃ p ∈ c.parts, ReadWay n g [] p l

theorem parts_openReads {n : String} {keys : Option (List String)} {p : Fragment} {r : OpenRead} (hr : r ∈ p.openReads n keys []) :
    ∀ {c : Command}, p ∈ c.parts → r ∈ c.openReads n keys
  | .gated _ c, h => parts_openReads (c := c) hr h
  | .create _ _ _ q, h | .set _ q, h | .assert q, h | .query _ q, h => by
    unfold Command.parts at h
    unfold Command.openReads
    split at h
    · cases h
    · rename_i hc
      cases List.mem_singleton.1 h
      rw [ite_eq_right hc]; exact hr
  | .empty .., h | .drop .., h => by cases h
  | .dml _ .truncate, h => by cases h
  | .dml _ (.delete e), h => by cases List.mem_singleton.1 h; exact hr
  | .dml _ (.insert ss), h => by
    obtain ⟨s, hs, h⟩ := List.mem_flatMap.1 h
    refine List.mem_flatMap.2 ⟨s, hs, ?_⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_append_left _ hr
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      rw [allOpen_eq]; exact List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, hr⟩)
  | .dml _ (.update e sets), h => by
    simp only [Command.openReads, Dml.openReads, allOpen_eq]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_flatMap.2 ⟨e, .head _, hr⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      exact List.mem_flatMap.2 ⟨e, .tail _ he, hr⟩
  | .dml _ (.merge s e cs), h => by
    simp only [Command.openReads, Dml.openReads, allOpen_eq]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_append_left _ hr
    · refine List.mem_append_right _ ?_
      rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_flatMap.2 ⟨e, .head _, hr⟩
      · obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 h
        rcases List.mem_cons.1 h with rfl | h
        · exact List.mem_flatMap.2 ⟨c.cond, .tail _ (List.mem_flatMap.2 ⟨c, hc, .head _⟩), hr⟩
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
          exact List.mem_flatMap.2 ⟨a, .tail _ (List.mem_flatMap.2 ⟨c, hc, .tail _ ha⟩), hr⟩

/-- 題名: 絞り込みの無い読み取りが 1 つも挙がらない文では、行を変える文の式やソースの中も含めて、テーブルを読むどの場所でも、上のどれかの条件が分割の列を絞っているか、その読み取りは計算されない

変数:
* `n` — テーブルかビューの名前
* `keys` — 分割の列でありうる列の名前（小文字）
* `c` — 文。例: `ASSERT EXISTS(SELECT 1 FROM p.mart.events WHERE d = '2026-01-01')`
* `g` — 読むテーブルの列
* `l` — 読み取りの上にあるもの。外側が先 -/
theorem Command.openReads_places {n : String} {keys : Option (List String)} {c : Command} (h : c.openReads n keys = []) {g : Head} {l : List Layer} (p : c.ReadsAt n g l) : Caught (g.splits keys) l := by
  obtain ⟨q, hq, p⟩ := p
  exact (p.listed (keys := keys)).resolve_right fun ⟨r, hr, _⟩ => by
    have := parts_openReads hr hq
    rw [h] at this; exact List.not_mem_nil this

end Flowtract.GoogleSql.Tree

namespace Flowtract.Translate

open Flowtract.Proto (Descriptors)
open Flowtract.GoogleSql.Tree (Stmt Head Layer ReadWay HoldsSplit Caught Command)

variable {sha : ByteArray → String} {i : StepInput}

/-- 意味: ノード `x` が、読む文の一部として計算される、問い合わせ `s` のビュー（論理ビューかマテリアライズドビュー）であること。 -/
def Done.Computes (x : Done) (s : Stmt) : Prop :=
  x.raw.kind = .view ∧ (∃ v, x.source = .single v s) ∨ x.raw.kind = .materializedView ∧ x.source = .cached s

/-- 意味: `os` が、問い合わせ `s` の出力の列のうち、並び `l` の下の読み取りの分割の列 `ks` を持つものの名前（小文字）であること。 -/
def Outputs (s : Stmt) (ks : List GoogleSql.Tree.ColId) (l : List Layer) (os : List String) : Prop :=
  ∀ o, o ∈ os ↔ ∃ c ∈ s.output, c.1.toLower = o ∧ HoldsSplit ks l c.2.id

/-- **A view hands the demand on to its reader.**

意味: 並び `ds` のビュー `v` の中に、`d` のテーブルを読むところ（ビューのビューを通すものも）か、その過去の版を読むところで、ビューの中のどの条件も絞らず、計算もされるものがあり、`os` が、その分割の列を持つ `v` の列の名前であること。
ビューの読むビューは、並びの中で先に立つ。 -/
inductive LeavesOpen (d : Done) : List Done → String → List String → Prop
  | table {ds x s n g l os} : x.Computes s → n ∈ readAs d.raw.name s → ReadWay n g [] (.scan s.scan) l → ¬ Caught (g.splits (d.raw.filterOn.map ([·.toLower]))) l →
      Outputs s (g.splits (d.raw.filterOn.map ([·.toLower]))) l os → LeavesOpen d (ds ++ [x]) x.raw.name os
  | view {ds x s v ks g l os} : LeavesOpen d ds v ks → x.Computes s → ReadWay v g [] (.scan s.scan) l → ¬ Caught (g.splits (some ks)) l →
      Outputs s (g.splits (some ks)) l os → LeavesOpen d (ds ++ [x]) x.raw.name os
  | later {ds x v os} : LeavesOpen d ds v os → x.raw.name ≠ v → LeavesOpen d (ds ++ [x]) v os

theorem mem_openColumns {s : Stmt} {n : String} {keys : Option (List String)} {g : Head} {l : List Layer} {ks : List GoogleSql.Tree.ColId} {os : List String} (hk : ∀ i, i ∈ g.splits keys ↔ i ∈ ks)
    (p : ReadWay n g [] (.scan s.scan) l) (hc : ¬ Caught ks l) (ho : Outputs s ks l os) : ∃ os' ∈ s.openColumns n keys, ∀ o, o ∈ os' ↔ o ∈ os := by
  obtain ⟨r, hr, w⟩ := (p.listed (keys := keys)).resolve_left fun h => hc ((GoogleSql.Tree.caught_congr hk l).1 h)
  refine ⟨_, List.mem_map_of_mem hr, fun o => ?_⟩
  rw [ho]
  simp only [List.mem_map, List.mem_filter, List.contains_iff_mem, w _, GoogleSql.Tree.holds_congr hk l]
  exact ⟨fun ⟨c, ⟨h1, h2⟩, h3⟩ => ⟨c, h1, h3, h2⟩, fun ⟨c, h1, h3, h2⟩ => ⟨c, ⟨h1, h2⟩, h3⟩⟩

theorem lookup_view {α : Type} {n : String} {a : α} : ∀ {l : List (String × α)}, l.lookup n = some a → (n, a) ∈ l
  | (m, b) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact .head _
    · exact .tail _ (lookup_view h)

theorem viewReads_snoc (d x : Done) (ds : List Done) : viewReads d (ds ++ [x]) = match x.raw.kind, x.source with
    | .view, .single _ s | .materializedView, .cached s => (x.raw.name, ((readAs d.raw.name s).flatMap (s.openColumns · (d.raw.filterOn.map ([·.toLower]))) ++
        (viewReads d ds).flatMap fun v => v.2.flatMap fun ks => s.openColumns v.1 (some ks)).eraseDups) :: viewReads d ds
    | _, _ => viewReads d ds := by
  unfold viewReads; rw [List.foldl_append]; rfl

/-- 題名: ビューの中に、テーブルを絞らずに読むところがあれば、ビューのビューを通すものも、読み手が絞らなければならない読み取りとして挙がり、そこで挙がる列は、その分割の列を持つビューの列と同じである

変数:
* `d` — 絞り込みを要求するテーブルのノード
* `ds` — ノードの並び。依存先が先に並ぶ
* `v` — ビューの名前
* `os` — 分割の列を持つ、ビューの列の名前 -/
theorem viewReads_open {d : Done} {ds : List Done} {v : String} {os : List String} (h : LeavesOpen d ds v os) :
    ∃ rs, (viewReads d ds).lookup v = some rs ∧ ∃ os' ∈ rs, ∀ o, o ∈ os' ↔ o ∈ os := by
  have at_ : ∀ {ds : List Done} {x : Done} {s : Stmt} {os'}, x.Computes s → os' ∈ ((readAs d.raw.name s).flatMap (s.openColumns · (d.raw.filterOn.map ([·.toLower]))) ++
      (viewReads d ds).flatMap fun v => v.2.flatMap fun ks => s.openColumns v.1 (some ks)) → ∃ rs, (viewReads d (ds ++ [x])).lookup x.raw.name = some rs ∧ os' ∈ rs := by
    intro ds x s os' hx hm
    rw [viewReads_snoc]
    rcases hx with ⟨h1, v, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> exact ⟨_, by rw [List.lookup_cons, beq_self_eq_true], List.mem_eraseDups.2 hm⟩
  induction h with
  | table hx hn p hc ho =>
    obtain ⟨os', h1, h2⟩ := mem_openColumns (fun _ => .rfl) p hc ho
    obtain ⟨rs, h3, h4⟩ := at_ hx (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hn, h1⟩))
    exact ⟨rs, h3, os', h4, h2⟩
  | view _ hx p hc ho ih =>
    obtain ⟨rs, h3, ks', h4, h5⟩ := ih
    obtain ⟨os', h1, h2⟩ := mem_openColumns (GoogleSql.Tree.splits_congr h5 _) p hc ho
    obtain ⟨rs', h6, h7⟩ := at_ hx (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, lookup_view h3, List.mem_flatMap.2 ⟨ks', h4, h1⟩⟩))
    exact ⟨rs', h6, os', h7, h2⟩
  | @later ds x v os _ hx ih =>
    obtain ⟨rs, h1, h2⟩ := ih
    refine ⟨rs, ?_, h2⟩
    have hb : (v == x.raw.name) = false := by simpa using fun e => hx e.symm
    rw [viewReads_snoc]
    split <;> first | exact h1 | (rw [List.lookup_cons, hb]; exact h1)

/-- **No statement that is delivered reads a table without the filter its settings demand**, at whatever depth, and through however many views.

題名: 渡された変換では、設定が絞り込みを要求するテーブルを、過去の版も含めて、どの文が、どれだけ深い所で、いくつのビューを通して読んでも、読み取りの上のどれかの条件が、分割の列を絞っているか、その読み取りは計算されない

ビューの中の条件が絞っている読み取りは、読み手に何も求めない。そうでなければ、分割の列を持つビューの列を、読み手の条件が絞っている。ビュー自身の問い合わせについては、ここで断らず、読むほうで断る。`visits` に、送る文と、その文が挙げるテーブルの組が、どれだけ入っているかは、`step_open_inputs` が述べる。ビューの読むビューが並びの中で先に立つことは、`step_needed` が述べる。

述べていないこと: BigQuery が、その条件（`GoogleSql.Tree.Expr.prunes`）を、その場所で絞り込みと認めること。認めるか確かめていない場所の読み取りについては、文を名指す前提が残る（`step_filter`）。COPY と CLONE の元の読み取り。どこからも参照されない `WITH` の中の読み取り。テーブルの行を変える文の条件（`step_merge_filtered`）。設定に要求が無く、文が要求を付けるテーブル。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — 絞り込みを要求するテーブルのノード。例: `p.mart.events` のもの
* `x` — 文を送るノード。`e` 自身でもよい
* `a` — 文と、文に書かれたテーブルかビューの名前
* `g` — 読むテーブルかビューの列
* `l` — 読み取りの上にあるもの。外側が先
* `os` — `e` の分割の列を持つ、ビューの列の名前 -/
theorem step_reads_filtered {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, e.raw.filterOn.isSome = true → ∀ x ∈ done, x.raw.kind ≠ .view → x.raw.kind ≠ .materializedView → ∀ a ∈ x.visits, ∀ g l, a.2.ReadsAt a.1 g l →
        (GoogleSql.Tree.current a.1 = e.raw.name → Caught (g.splits (e.raw.filterOn.map ([·.toLower]))) l) ∧ ∀ os, LeavesOpen e done a.1 os → Caught (g.splits (some os)) l := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.made, hds, hd, fun e he hq x hx hv hm a ha g l hr => ?_⟩
  have key : breaksDemand done e a = false := Bool.eq_false_iff.2 fun hu => by
    obtain ⟨_, hc, -⟩ := hd.fits
    unfold crossFault? at hc
    have hc := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).2).1
    have hc := List.findSome?_eq_none_iff.1 hc e he
    rw [ite_eq_right (by simp [Option.isSome_iff_ne_none.1 hq])] at hc
    refine List.find?_eq_none.1 (Option.map_eq_none_iff.1 hc) x hx ?_
    simp only [Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨hv, hm⟩, List.any_eq_true.2 ⟨a, ha, hu⟩⟩
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.1 key
  refine ⟨fun hn => Command.openReads_places ?_ hr, fun os ho => ?_⟩
  · rw [hn, beq_self_eq_true, Bool.or_true, Bool.true_and] at h1
    exact List.isEmpty_iff.1 (by simpa using (Bool.or_eq_false_iff.1 h1).2)
  · obtain ⟨rs, h3, os', h4, h5⟩ := viewReads_open ho
    rw [h3, Option.any_some] at h2
    have h6 := List.any_eq_false.1 h2 os' h4
    exact (GoogleSql.Tree.caught_congr (GoogleSql.Tree.splits_congr h5 g) l).1 (Command.openReads_places (List.isEmpty_iff.1 (by simpa using h6)) hr)

end Flowtract.Translate
