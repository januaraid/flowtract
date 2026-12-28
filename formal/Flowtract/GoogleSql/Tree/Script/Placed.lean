import Flowtract.GoogleSql.Tree.RenumberCalls
import Flowtract.GoogleSql.Tree.RenumberMean
import Flowtract.GoogleSql.Tree.Script.Inner
import Flowtract.GoogleSql.Tree.Script.UnderZone

/-!
# Flowtract.GoogleSql.Tree.Script.Placed — the body that stands for a call is the body of the function

The definition of a kept call (`CallSite`) has the body of the function with other column numbers, and with the time zone of the script written in. The function itself has a definition of its
own, `ScopeFun.written`: the body as the function was made, read on its parameters. `CallSite.statedB` compares the two, for every call that is replaced, and refuses what it cannot confirm.
The functions that the analyzer expands itself have no such call.
`FunDef.ev_renumber`, `FunDef.zoned_named` and `FunDef.zoned_held` say what a yes means, `CallSite.stated_means` joins them: the call has the outcomes of the function on the values of the arguments, under the default time zone that the script set.

The other half, that the statement with the bodies put in means the statement with the calls, is `Script.Variables`.
-/

namespace Flowtract.GoogleSql.Tree

open Proto (Msg Val)
open Core (Value Err)

variable {M : Meaning}

/-! ## Definitions with other column numbers -/

/-- 意味: 関数の定義の、引数と本体の列の番号を付け替えたもの。 -/
def FunDef.renumber (π : Renumber) (d : FunDef) : FunDef := ⟨d.params.map (·.renumber π), d.type, d.body.renumber π⟩

/-- 題名: 関数の定義の列の番号を付け替えても、引数の値に許される結果は変わらない

変数:
* `π` — 番号の付け替え
* `d` — 関数の定義
* `vs` — 引数の値
* `res` — 結果 -/
theorem FunDef.ev_renumber (π : Renumber) (d : FunDef) (vs : List Value) (res : Except Err Value) : (d.renumber π).Ev M vs res ↔ d.Ev M vs res := by
  have h := Expr.ev_renumber π M (.mk (fun _ _ => False) []) .empty (.of (d.params.map (·.id)) vs) d.body res
  rw [of_renumber, empty_renumber, List.map_map] at h
  simp only [FunDef.Ev, FunDef.renumber, List.length_map, List.map_map]
  exact and_congr_right fun _ => h

/-- 意味: 2 つの定義が同じであることの検査。`n` は、深さの上限。 -/
def FunDef.sameB (n : Nat) (d e : FunDef) : Bool := decide (d.params = e.params) && decide (d.type = e.type) && Expr.same n d.body e.body

theorem FunDef.sameB_eq {n : Nat} {d e : FunDef} (h : d.sameB n e = true) : d = e := by
  simp only [FunDef.sameB, Bool.and_eq_true, decide_eq_true_eq] at h
  cases d; cases e
  simp only [FunDef.mk.injEq]
  exact ⟨h.1.1, h.1.2, Expr.same_eq _ _ _ h.2⟩

/-! ## Definitions under a time zone -/

/-- 意味: 書き入れたタイムゾーンの読み方。名前が文に書かれていれば定数、計算したものなら引数の列。 -/
def ZoneSet.place : ZoneSet → ZoneAt
  | .named z => .text z
  | .held => .read false

/-- 意味: タイムゾーンの列 `zc` のうち、書き入れた定義の引数に残るもの。計算したタイムゾーンだけが残る。 -/
def ZoneSet.handed (zc : Col) : ZoneSet → List Col
  | .named _ => []
  | .held => [zc]

/-- 意味: 定義 `d` が、最後の引数がタイムゾーンである定義 `e` の本体に、タイムゾーンを書き入れたものであること。名前が文に書かれていれば定数を書き入れ、最後の引数は無くなる。起点を省いた `TIMESTAMP_BUCKET` に起点を書き入れることは、`k` のときだけ認める。 -/
def FunDef.zonedB (k : Bool) (n : Nat) (z : ZoneSet) (e d : FunDef) : Bool :=
  match e.params.getLast? with
  | none => false
  | some zc => decide (e.type = d.type) && !(e.params.dropLast.any fun c => decide (c.id = zc.id)) &&
    decide (d.params = e.params.dropLast ++ z.handed zc) &&
    Expr.zonedB k zc n (.read false) z.place e.body d.body

/-- 意味: 定義の本体に、起点を省いた `TIMESTAMP_BUCKET` が無いこと。 -/
def FunDef.noOrigin (d : FunDef) : Bool := d.body.noOrigin

/-- Where the body has no such bucket, a yes of the check is one that writes no origin. -/
theorem FunDef.zonedB_without {n : Nat} {z : ZoneSet} {e d : FunDef} {π : Renumber} (h : (e.renumber π).zonedB true n z d = true) (hn : e.noOrigin = true) :
    (e.renumber π).zonedB false n z d = true := by
  unfold FunDef.zonedB at h ⊢
  split at h
  · cases h
  · rw [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, (Tree.zonedB_without n).1 ((Expr.calls_renumber π _ e.body).trans hn) h.2⟩

theorem of_last {ids : List ColId} {i : ColId} : ∀ {vs : List Value} {v : Value}, vs.length = ids.length → i ∉ ids →
    Asn.of (ids ++ [i]) (vs ++ [v]) i = some v ∧ ∀ j, j ≠ i → Asn.of (ids ++ [i]) (vs ++ [v]) j = Asn.of ids vs j := by
  induction ids with
  | nil =>
    intro vs v h _
    cases vs with
    | nil => exact ⟨by simp [Asn.of], fun j hj => by simp [Asn.of, hj]⟩
    | cons => cases h
  | cons k ks ih =>
    intro vs v h hi
    cases vs with
    | nil => cases h
    | cons u us =>
      rw [List.mem_cons, not_or] at hi
      obtain ⟨h1, h2⟩ := ih (v := v) (Nat.succ.inj h) hi.2
      refine ⟨by simp only [List.cons_append, Asn.of, hi.1, ite_false, h1], fun j hj => ?_⟩
      simp only [List.cons_append, Asn.of]
      split
      · rfl
      · exact h2 j hj

theorem FunDef.zonedB_split {k : Bool} {n : Nat} {z : ZoneSet} {e d : FunDef} (h : e.zonedB k n z d = true) : ∃ cs zc, e.params = cs ++ [zc] ∧ zc.id ∉ cs.map (·.id) ∧
    d.params = cs ++ z.handed zc ∧
    Expr.zonedB k zc n (.read false) z.place e.body d.body = true := by
  unfold FunDef.zonedB at h
  split at h
  · cases h
  · rename_i zc hz
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false] at h
    have hs : e.params.dropLast ++ [zc] = e.params := by
      obtain ⟨ys, hy⟩ := List.getLast?_eq_some_iff.1 hz
      rw [hy, List.dropLast_concat]
    refine ⟨e.params.dropLast, zc, hs.symm, fun hm => ?_, h.1.2, h.2⟩
    obtain ⟨c, hc, h1⟩ := List.mem_map.1 hm
    exact h.1.1.2 c hc h1

/-- 題名: 名前の分かるタイムゾーンを書き入れた本体に許される結果は、それを既定のタイムゾーンとしたときの、書かれたとおりの本体に許される結果である

変数:
* `k` — 起点を省いた TIMESTAMP_BUCKET を認めるかどうか
* `n` — 検査の深さの上限
* `z` — タイムゾーンの名前
* `e` — 書かれたとおりの本体の定義。最後の引数は、既定のタイムゾーン
* `d` — 書き入れた定義
* `vs` — 引数の値
* `res` — 結果 -/
theorem FunDef.zoned_named [M.EngineWhole] {k : Bool} {n : Nat} {z : String} {e d : FunDef} (h : e.zonedB k n (.named z) d = true) (vs : List Value) (res : Except Err Value) :
    (e.Ev (M.under (some (.str z))) (vs ++ [some (.str z)]) res → d.Ev M vs res) ∧
      (M.PlainCasts ∧ (k = true → M.OriginHolds (some (.str z))) → d.Ev M vs res → e.Ev (M.under (some (.str z))) (vs ++ [some (.str z)]) res) := by
  obtain ⟨cs, zc, h1, h2, h3, h4⟩ := FunDef.zonedB_split h
  simp only [ZoneSet.handed, ZoneSet.place, List.append_nil] at h3 h4
  have hr (hl : vs.length = cs.length) : ZoneRows zc (some (.str z)) (.read false) (.text z) .empty (.of (e.params.map (·.id)) (vs ++ [some (.str z)])) .empty (.of (d.params.map (·.id)) vs) := by
    obtain ⟨h5, h6⟩ := of_last (vs := vs) (v := some (.str z)) (by rw [List.length_map]; exact hl) h2
    rw [h1, h3, List.map_append]
    exact ⟨fun _ _ => rfl, fun i hi => (h6 i hi).symm, h5, rfl⟩
  constructor
  · rintro ⟨hl, hv⟩
    have hl' : vs.length = cs.length := by rw [h1] at hl; simpa using hl
    exact ⟨h3 ▸ hl', (((zonedB_both n).1 _ _ (hr hl') h4).1).ev hv⟩
  · rintro hM ⟨hl, hv⟩
    rw [h3] at hl
    exact ⟨by rw [h1]; simp [hl], (((zonedB_both n).1 _ _ (hr hl) h4).2 hM).ev hv⟩

/-- 題名: スクリプトが計算したタイムゾーンを引数として渡す本体に許される結果は、その値を既定のタイムゾーンとしたときの、書かれたとおりの本体に許される結果である

変数:
* `k` — 起点を省いた TIMESTAMP_BUCKET を認めるかどうか
* `n` — 検査の深さの上限
* `e` — 書かれたとおりの本体の定義。最後の引数は、既定のタイムゾーン
* `d` — タイムゾーンを読むように書き直した定義
* `vs` — 引数の値
* `v` — タイムゾーンの値
* `res` — 結果 -/
theorem FunDef.zoned_held [M.EngineWhole] {k : Bool} {n : Nat} {e d : FunDef} (h : e.zonedB k n .held d = true) (vs : List Value) (v : Value) (hl : vs.length + 1 = e.params.length)
    (res : Except Err Value) :
    (e.Ev (M.under v) (vs ++ [v]) res → d.Ev M (vs ++ [v]) res) ∧ (M.PlainCasts ∧ (k = true → M.OriginHolds v) → d.Ev M (vs ++ [v]) res → e.Ev (M.under v) (vs ++ [v]) res) := by
  obtain ⟨cs, zc, h1, h2, h3, h4⟩ := FunDef.zonedB_split h
  simp only [ZoneSet.handed, ZoneSet.place] at h3 h4
  have hl' : vs.length = cs.length := by rw [h1] at hl; simpa using hl
  have hr : ZoneRows zc v (.read false) (.read false) .empty (.of (e.params.map (·.id)) (vs ++ [v])) .empty (.of (d.params.map (·.id)) (vs ++ [v])) := by
    have h5 := (of_last (vs := vs) (v := v) (by rw [List.length_map]; exact hl') h2).1
    rw [h1, h3, List.map_append]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, h5, h5⟩
  have hp : d.params = e.params := h3.trans h1.symm
  exact ⟨fun hv => ⟨hp ▸ hv.1, (((zonedB_both n).1 _ _ hr h4).1).ev hv.2⟩, fun hM hv => ⟨hp ▸ hv.1, (((zonedB_both n).1 _ _ hr h4).2 hM).ev hv.2⟩⟩

/-! ## The definition of a function, and of a call of it -/

/-- 意味: 式の中の、既定のタイムゾーンを読む所（`@@time_zone`）を、式 `z` に置き換えたもの。 -/
def zoneRead (z : Msg) (m : Msg) : Msg :=
  mapUnless (fun _ => false) (fun m => match m with
    | .mk "googlesql.AnyResolvedExprProto" [("resolved_system_variable_node", [.msg (.mk "googlesql.ResolvedSystemVariableProto" _)])] => z
    | _ => m) m

/-- 意味: スクリプトの関数の定義。作ったときの本体を、引数の列の上で読んだもの。引数の列の番号は、本体の番号のすぐ後から始まる。 -/
def ScopeFun.written (env : Env) (f : ScopeFun) : V FunDef := f.stated env (lastColumn f.body + 1) f.body

/-- **What the script as it is written has for its functions**: one definition for each, under its own name.

意味: 関数 `fs` の、読める定義を、関数の名前（`functionOwn`）で並べたもの。 -/
def ownedDefs (env : Env) (fs : List ScopeFun) : List (String × FunDef) := fs.filterMap fun f => match f.written env with
  | .ok d => some (functionOwn f.name, d)
  | .error _ => none

/-- 意味: `ScopeFun.written` と同じ定義に、既定のタイムゾーンを、最後の引数として加えたもの。本体の `@@time_zone` は、その引数を読む。 -/
def ScopeFun.writtenIn (env : Env) (f : ScopeFun) : V FunDef := do
  let text := ty.write (.simple "STRING")
  let col := argumentColumn (lastColumn f.body + 1 + f.params.length) "zone" text
  let zc ← colRule.parse col
  let d ← f.stated env (lastColumn f.body + 1) (zoneRead (columnRead col text) f.body)
  .ok { d with params := d.params ++ [zc] }

/-- The invented number of the output of a `WITH` is at most a little above those of the variables, so 1,000 numbers are kept free for them. If they were not enough, the comparison would fail.

意味: 本体の列の番号を `k` だけ進める付け替え。本体に現れない、ずっと後の番号が、空いた所に来る。 -/
def ScopeFun.moved (f : ScopeFun) (k : Nat) : Renumber :=
  .turn 0 (lastColumn f.body + f.params.length + 1000) (lastColumn f.body + f.params.length + 1000 + k) (Nat.zero_le _) (Nat.le_add_right ..)

/-- **The body of one replaced call, against the function.**

意味: 残した呼び出し `s` の定義が、呼ばれる関数の定義の、列の番号を付け替え、スクリプトが決めたタイムゾーンを書き入れただけのものであることの検査。 -/
def CallSite.statedB (env : Env) (n : Nat) (s : CallSite) : Bool :=
  match s.definition env with
  | .error _ => false
  | .ok (_, d) => match s.zone with
    | none => match s.fn.written env with
      | .ok e => (e.renumber (s.fn.moved s.shift)).sameB n d
      | .error _ => false
    | some z => match s.fn.writtenIn env with
      | .ok e => (e.renumber (s.fn.moved s.shift)).zonedB true n z d
      | .error _ => false

/-- **What a replaced call means.**

意味: 残した呼び出し `s` の定義 `d` の意味が、呼ばれる関数の意味であること。引数の値に許される結果は、スクリプトがタイムゾーンを決めていなければ、関数の定義に許される結果である。
決めていれば、それを既定のタイムゾーンとしたときの、関数の定義に許される結果である。計算したタイムゾーンは、呼び出しの最後の引数である。逆の向きは、型の変換の代わりになる関数が値だけで決まる意味 `M` で成り立つ。
どちらの向きも、GoogleSQL の関数の中に、別に計算される部分が無い `M`（`Meaning.EngineWhole`。変換が使う意味は、どれもそうである）について述べる。逆の向きには、本体に起点を省いた `TIMESTAMP_BUCKET` が無いか、起点の計算が失敗しない（`Meaning.OriginHolds`）ことも要る。 -/
def CallSite.Means (env : Env) (s : CallSite) (d : FunDef) : Prop :=
  match s.zone with
  | none => ∃ e, s.fn.written env = .ok e ∧ ∀ (M : Meaning) (vs : List Value) (res : Except Err Value), d.Ev M vs res ↔ e.Ev M vs res
  | some (.named z) => ∃ e, s.fn.writtenIn env = .ok e ∧ ∀ (M : Meaning) [M.EngineWhole] (vs : List Value) (res : Except Err Value),
      (e.Ev (M.under (some (.str z))) (vs ++ [some (.str z)]) res → d.Ev M vs res) ∧
        (M.PlainCasts → (M.OriginHolds (some (.str z)) ∨ e.noOrigin = true) → d.Ev M vs res → e.Ev (M.under (some (.str z))) (vs ++ [some (.str z)]) res)
  | some .held => ∃ e, s.fn.writtenIn env = .ok e ∧ ∀ (M : Meaning) [M.EngineWhole] (vs : List Value) (v : Value) (res : Except Err Value), vs.length + 1 = e.params.length →
      (e.Ev (M.under v) (vs ++ [v]) res → d.Ev M (vs ++ [v]) res) ∧
        (M.PlainCasts → (M.OriginHolds v ∨ e.noOrigin = true) → d.Ev M (vs ++ [v]) res → e.Ev (M.under v) (vs ++ [v]) res)

/-- 題名: 検査を通った呼び出しの定義は、呼ばれる関数を、引数の値と、スクリプトが決めた既定のタイムゾーンで計算したものと同じ意味である

変数:
* `env` — 本体を読むときに尋ねること
* `n` — 検査の深さの上限
* `s` — 残した呼び出し -/
theorem CallSite.stated_means {env : Env} {n : Nat} {s : CallSite} (h : s.statedB env n = true) : ∃ d, s.definition env = .ok (s.name, d) ∧ s.Means env d := by
  unfold CallSite.statedB at h
  split at h
  · cases h
  · rename_i nm d hd
    have hn : nm = s.name := by
      unfold CallSite.definition at hd
      obtain ⟨_, _, hd⟩ := bind_ok.1 hd
      obtain ⟨_, _, hd⟩ := bind_ok.1 hd
      cases hd; rfl
    subst hn
    refine ⟨d, hd, ?_⟩
    unfold CallSite.Means
    split at h
    · rename_i hz
      rw [hz]
      split at h
      · rename_i e he
        exact ⟨e, he, fun M vs res => by rw [← FunDef.sameB_eq h]; exact FunDef.ev_renumber ..⟩
      · cases h
    · rename_i z hz
      rw [hz]
      split at h
      · rename_i e he
        cases z with
        | named z =>
          refine ⟨e, he, fun M _ vs res => ?_⟩
          have h1 := FunDef.zoned_named (M := M) h vs res
          refine ⟨by simpa only [FunDef.ev_renumber] using h1.1, fun hM hO => ?_⟩
          rcases hO with hO | hn
          · simpa only [FunDef.ev_renumber] using h1.2 ⟨hM, fun _ => hO⟩
          · simpa only [FunDef.ev_renumber] using (FunDef.zoned_named (M := M) (FunDef.zonedB_without h hn) vs res).2 ⟨hM, nofun⟩
        | held =>
          refine ⟨e, he, fun M _ vs v res hl => ?_⟩
          have hl' : vs.length + 1 = (e.renumber (s.fn.moved s.shift)).params.length := by simpa [FunDef.renumber] using hl
          have h1 := FunDef.zoned_held (M := M) h vs v hl' res
          refine ⟨by simpa only [FunDef.ev_renumber] using h1.1, fun hM hO => ?_⟩
          rcases hO with hO | hn
          · simpa only [FunDef.ev_renumber] using h1.2 ⟨hM, fun _ => hO⟩
          · simpa only [FunDef.ev_renumber] using (FunDef.zoned_held (M := M) (FunDef.zonedB_without h hn) vs v hl' res).2 ⟨hM, nofun⟩
      · cases h

/-- 題名: タイムゾーンの決まっていない所の、検査を通った呼び出しの定義は、呼ばれる関数の定義の、列の番号を付け替えただけのものである

変数:
* `env` — 本体を読むときに尋ねること
* `n` — 検査の深さの上限
* `s` — 残した呼び出し
* `d` — その定義 -/
theorem CallSite.stated_same {env : Env} {n : Nat} {s : CallSite} {nm : String} {d : FunDef} (h : s.statedB env n = true) (hz : s.zone = none) (hd : s.definition env = .ok (nm, d)) :
    ∃ e π, s.fn.written env = .ok e ∧ d = e.renumber π := by
  unfold CallSite.statedB at h
  rw [hd, hz] at h
  dsimp only at h
  split at h
  · rename_i e he; exact ⟨e, _, he, (FunDef.sameB_eq h).symm⟩
  · cases h

/-! ## Every replaced call -/

mutual
/-- 意味: `rebuild` が、`f` のどの 1 歩でも保たれる性質 `P` を、全体でも保つこと。 -/
theorem rebuild_keeps {σ : Type} {f : σ → Msg → Msg × σ} {P : σ → Prop} (hf : ∀ n m, P n → P (f n m).2) : ∀ (m : Msg) (n : σ), P n → P (rebuild f m n).2
  | .mk _ fs, n, h => hf _ _ (rebuildF_keeps hf fs n h)
theorem rebuildF_keeps {σ : Type} {f : σ → Msg → Msg × σ} {P : σ → Prop} (hf : ∀ n m, P n → P (f n m).2) : ∀ (fs : List (String × List Val)) (n : σ), P n → P (rebuildF f fs n).2
  | [], _, h => h
  | (_, vs) :: rest, n, h => rebuildF_keeps hf rest _ (rebuildV_keeps hf vs n h)
theorem rebuildV_keeps {σ : Type} {f : σ → Msg → Msg × σ} {P : σ → Prop} (hf : ∀ n m, P n → P (f n m).2) : ∀ (vs : List Val) (n : σ), P n → P (rebuildV f vs n).2
  | [], _, h => h
  | .msg m :: vs, n, h => rebuildV_keeps hf vs _ (rebuild_keeps hf m n h)
  | .int _ :: vs, n, h | .nat _ :: vs, n, h | .str _ :: vs, n, h | .bool _ :: vs, n, h | .enum _ :: vs, n, h | .bytes _ :: vs, n, h | .double _ :: vs, n, h
  | .float _ :: vs, n, h => rebuildV_keeps hf vs n h
end

/-- 意味: 残した呼び出し `s` が、関数 `fs` のどれかの呼び出しを、タイムゾーン `zone` の下で残したもので、引数の型が、関数の引数の型と同じであること。 -/
def CallSite.From (fs : List ScopeFun) (zone : Option ZoneSet) (s : CallSite) : Prop :=
  s.zone = zone ∧ s.fn ∈ fs ∧ ∃ args, callIn? fs s.call = some (s.fn, args) ∧ args.length = s.fn.params.length ∧
    ∀ a ∈ args.zip s.fn.params, (typeOf 8 a.1).map ty.parse = some (.ok a.2.2)

theorem callIn?_from {fs : List ScopeFun} {m : Msg} {f : ScopeFun} {args : List Msg} (h : callIn? fs m = some (f, args)) :
    f ∈ fs ∧ args.length = f.params.length ∧ ∀ a ∈ args.zip f.params, (typeOf 8 a.1).map ty.parse = some (.ok a.2.2) := by
  unfold callIn? at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, g, hg, h⟩ := h
    obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨List.mem_of_find?_eq_some hg, hc.1.2, fun a ha => ?_⟩
    have := List.all_eq_true.1 hc.2 a ha
    split at this
    · rename_i h1; rw [h1, of_decide_eq_true this]
    · cases this
  · cases h

theorem keptCalls_from (fs : List ScopeFun) (zone : Option ZoneSet) (once : Msg → Msg → Bool) (m : Msg) : ∀ s ∈ (keptCalls fs zone once m).2, s.From fs zone := by
  unfold keptCalls
  split
  · intro s hs; cases hs
  · refine rebuild_keeps (P := fun x : Nat × List CallSite => ∀ s ∈ x.2, s.From fs zone) (fun n m' h => ?_) m _ (fun s hs => by cases hs)
    unfold keepCall
    split
    · exact h
    · rename_i f args hc
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact h s hs
      · obtain ⟨h1, h2, h3⟩ := callIn?_from hc
        cases List.mem_singleton.1 hs
        exact ⟨rfl, h1, args, hc, h2, h3⟩

/-- **The kept call hands over exactly the arguments that were written, each computed once.**

題名: 関数の呼び出しを残したものは、書かれた引数を、書かれた順に、それぞれ 1 度だけ計算して渡す

計算の要る引数は、呼び出しを囲む `WITH` の変数になり、呼び出しはその列を読む。計算したタイムゾーンは、最後に渡す。

変数:
* `fs` — スクリプトの関数
* `zone` — スクリプトが決めたタイムゾーン
* `once` — 本体が引数を 1 度だけ読むことの検査
* `x` — 使った番号と、それまでに残した呼び出し
* `m` — 呼び出し
* `f` — 呼ばれる関数
* `args` — 書かれた引数 -/
theorem keepCall_hands {fs : List ScopeFun} {zone : Option ZoneSet} {once : Msg → Msg → Bool} {x : Nat × List CallSite} {m : Msg} {f : ScopeFun} {args : List Msg}
    (h : callIn? fs m = some (f, args)) : ∃ (ps : List Placed) (still : Msg → Bool) (name : String) (types : List Msg),
      ps.map (·.arg) = args ∧ ps.map (·.name) = f.params.map (·.1) ∧
      (let values := (ps.map fun p => if still p.arg then p.arg else columnRead p.col p.type) ++ if zone = some .held then [ZoneSet.held.msg] else []
        let call := if types.isEmpty then valueMsg name (ty.write f.type) else callMsg name types values (ty.write f.type) false
        let computed := ps.filter fun p => !still p.arg
        (keepCall fs zone once x m).1 = if computed.isEmpty then call else withMsg (ty.write f.type) (computed.map fun p => (p.col, p.arg)) call) := by
  have hl := (callIn?_from h).2.1
  unfold keepCall
  rw [h]
  refine ⟨(args.zip f.params).zipIdx.map fun y => ⟨y.1.2.1, y.1.1, argumentColumn (x.1 + lastColumn f.body + 1 + y.2) y.1.2.1 (ty.write y.1.2.2), ty.write y.1.2.2⟩,
    fun a => isStill a || x.2.any fun s => s.still && keepCall.isCallOf s.name a, _, _, ?_, ?_, rfl⟩
  · rw [List.map_map, Function.comp_def]
    show (List.map (fun y : ((Msg × (String × Ty)) × Nat) => y.1.1) _) = _
    rw [show (fun y : ((Msg × (String × Ty)) × Nat) => y.1.1) = Prod.fst ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst, List.map_fst_zip (Nat.le_of_eq hl)]
  · rw [List.map_map, Function.comp_def]
    show (List.map (fun y : ((Msg × (String × Ty)) × Nat) => y.1.2.1) _) = _
    rw [show (fun y : ((Msg × (String × Ty)) × Nat) => y.1.2.1) = (fun q : Msg × (String × Ty) => q.2.1) ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst,
      show (fun q : Msg × (String × Ty) => q.2.1) = Prod.fst ∘ Prod.snd from rfl, ← List.map_map, List.map_snd_zip (Nat.le_of_eq hl.symm)]

/-- 意味: 残した呼び出しの名前が、スクリプトの関数の呼び出しを表し、呼ばれる関数の名前（`functionOwn`）を取り出せて、その文のどの呼び出しの名前 `names` も、それと違うこと。 -/
def CallSite.namedB (names : List String) (s : CallSite) : Bool :=
  decide (calledOwn s.name = functionOwn s.fn.name) && calledPrefix.toList.isPrefixOf s.name.toList && names.all (· ≠ functionOwn s.fn.name)

/-- 意味: 残した呼び出し `sites` のどれもが、名前から呼ばれる関数が分かり、 `CallSite.statedB` を通り、名前が互いに違うことの検査。 -/
def sitesB (env : Env) (n : Nat) (sites : List CallSite) : Bool := decide (sites.map (·.name)).Nodup && sites.all (·.statedB env n) && sites.all (·.namedB (sites.map (·.name)))

end Flowtract.GoogleSql.Tree
