import Flowtract.Translate.Refusal

/-!
# Flowtract.Translate.Ends — how a run of the conversion ends, and what it asks first
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.Proto (Descriptors)

/-! ## The exit code -/

/-- 題名: 変換の実行が終わるとき、終了コードが 0 なのは、変換を渡したときだけで、ほかのどの終わりでも 2 以上である

読み取りが断った答えをそのまま返す終わりも含む。そこで、検証の不成立（1）と取り違えられる終わりは無い。

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `readMessage` — 読み取りの拒否を 1 行にしたもの
* `f` — シェルが出すもの
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_exit (sha : ByteArray → String) (i : StepInput) (readMessage : Adapter.Answer → String) (f : Final) (h : (step sha i).final? readMessage = some f) :
    (f.exit = 0 ∧ ∃ format toFile d, step sha i = .done format toFile d) ∨ 2 ≤ f.exit := by
  cases hs : step sha i with
  | need rs left => rw [hs] at h; cases h
  | done format toFile d =>
    refine .inl ⟨?_, _, _, _, rfl⟩
    rw [hs] at h
    cases toFile <;> cases format <;> cases h <;> rfl
  | stopped c t =>
    rw [hs] at h; cases h
    exact .inr (step_stopped_exit sha i c t hs)
  | refused a =>
    rw [hs] at h; cases h
    unfold step at hs
    split at hs
    · cases hs
    · rename_i e he
      have := run_refuses sha i e he
      cases e <;> cases hs
      exact .inr this

/-! ## The first request -/

theorem mapM_all {α β ε : Type} {f : α → Except ε β} {g : α → β} (h : ∀ a, f a = .ok (g a)) : ∀ l : List α, l.mapM f = .ok (l.map g)
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, h a, mapM_all h l]; rfl

theorem mapM_length {α β ε : Type} {f : α → Except ε β} : ∀ {l : List α} {r : List β}, l.mapM f = .ok r → r.length = l.length
  | [], r, h => by cases h; rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, hl, h⟩ := bind_ok h
    cases h
    simp [mapM_length hl]

/-- With no answer at all, round A asks for the names of every node. -/
theorem roundA_first (ds : Descriptors) {sqls : List (RawNode × String)} {asked : List Request} (hl : asked.length = sqls.length) (hn : asked ≠ []) :
    roundA ds [] sqls asked = stopNeed [] asked := by
  have e : roundA ds [] sqls asked =
      ((sqls.zip asked).mapM (namesAnswer ds []) >>= fun namesAnswers => do
        let missing := namesAnswers.filterMap fun (_, _, r, a) => if a.isNone then some r else none
        if !missing.isEmpty then stopNeed [] missing
        let _ ← namesAnswers.mapM fun (n, _, _, a) => readsKnown n (a.map (·.1))
        pure (namesAnswers.filterMap fun (n, sql, r, a) =>
          a.map fun (names, payload) => ⟨n, sql, r, names, payload⟩)) := rfl
  have hm : (((sqls.zip asked).map fun x : (RawNode × String) × Request => (x.1.1, x.1.2, x.2, (none : Option (List String × ByteArray)))).filterMap
      fun (_, _, r, a) => if a.isNone then some r else none) = asked := by
    rw [List.filterMap_map]
    show (sqls.zip asked).filterMap (some ∘ Prod.snd) = _
    rw [List.filterMap_eq_map, List.map_snd_zip (by omega)]
  have ha : (sqls.zip asked).mapM (namesAnswer ds []) = .ok ((sqls.zip asked).map fun x => (x.1.1, x.1.2, x.2, none)) := mapM_all (fun _ => rfl) _
  rw [e, ha, ok_bind]
  dsimp only
  rw [hm]
  cases asked with
  | nil => exact absurd rfl hn
  | cons => rfl

/-- What fits whatever was answered is no request. -/
theorem Refuses.no_need {α : Type} {N : String → String → Prop} {m : M α} (h : ∀ k, Refuses k N m) {l : List Request} {n : Nat} : m ≠ .error (.need l n) := fun he => by
  have := h (List.replicate requestLimit ⟨"", .trap ""⟩) _ he
  exact absurd this.2.1 (by simp)

theorem fixed_nodes {sha : ByteArray → String} {i : StepInput} {f : Fixed} (h : fixed sha i = .ok f) : f.static.sqls ≠ [] := by
  have hf := fixed_facts h
  obtain ⟨_, _, _, -, -, -, -, -, -, -, hc, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
  intro e
  have hn := hf.names
  rw [e] at hn
  have := (Adapter.targetClosure_sound _ _ _ hc)
  rw [← hn] at this
  simp at this

/-- **What is asked first is known before any answer.** Later answers do not change it: the judgements up to there, and so the requests, are the same in every step (`fixed_responses`).

題名: まだ答えの無い段が解析器に尋ねるのは、対象の依存閉包のすべてのノードの、テーブル名を求める要求で、それは、答えによらない判定だけで決まる

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `rs` — 尋ねる要求
* `left` — 続きの回数の上限
* `f` — どの回の答えにも同じに決まるもの
* `ds` — 記述子 -/
theorem step_first (sha : ByteArray → String) (i : StepInput) (hi : i.responses = []) (rs : List Request) (left : Nat) (h : step sha i = .need rs left) :
    ∃ f ds, fixed sha i = .ok f ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ namesRequests ds f.static.sqls = .ok rs := by
  have h : run sha i = .error (.need rs left) := by
    unfold step at h
    split at h
    · cases h
    · rename_i e he; cases e <;> cases h; exact he
  unfold run at h
  split at h
  · rename_i e he
    cases h
    exact absurd he (Refuses.no_need fun _ => refuses_fixed _ _)
  · rename_i f hf
    split at h
    · cases h
    · rename_i ds hds
      refine ⟨f, ds, hf, hds, ?_⟩
      cases ha : namesRequests ds f.static.sqls with
      | error e =>
        have hp : prepared sha ds i.responses f = .error e := by
          rw [hi]; unfold prepared; rw [show checkResponses _ [] = .ok () from rfl, ok_bind, ha]; rfl
        rw [hp] at h
        cases h
        exact absurd ha (Refuses.no_need (N := fun _ _ => True) fun _ => refuses_mapM _ fun _ _ => refuses_encode _ _ _ _)
      | ok asked =>
        have hl : asked.length = f.static.sqls.length := mapM_length ha
        have hn : asked ≠ [] := fun e => fixed_nodes hf (List.length_eq_zero_iff.1 (by rw [← hl, e]; rfl))
        have hp : prepared sha ds i.responses f = .error (.need asked requestLimit) := by
          rw [hi]; unfold prepared; rw [show checkResponses _ [] = .ok () from rfl, ok_bind, ha, ok_bind, roundA_first ds hl hn]; rfl
        rw [hp] at h
        cases h
        rfl

/-! ## Dependencies that the SQL has and the project does not declare -/

/-- 題名: 依存閉包のノードの SQL が、宣言された依存先に当たらない名前か、自分自身を、作成のクエリで読むものとして照合にかかるとき、終了コード 3 で断る

テーブル名の答えがそろい、それより前の判定をすべて通ったときのことである。自分自身を読むことがここに至るのは、論理ビューとマテリアライズドビューである。行を書くノードは、前の判定が 4 で断る（`step_own_read_refused`）か、文を 1 つずつ読むときに調べる。

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `g` — 照合に使う依存グラフ
* `target` — 対象
* `closure` — 対象の依存閉包
* `n` — 依存閉包のノードの名前
* `node` — グラフの中のそのノード
* `r` — SQL が読む名前
* `x` — その名前が指すもの -/
theorem step_undeclared_refused (sha : ByteArray → String) (i : StepInput) (g : Dependency.Graph) (target : String) (closure : List String)
    (hr : DependenciesReached sha i g target closure) (n : String) (hn : n ∈ closure) (node : Dependency.Node) (hf : g.find? n = some node) (r : String) (hm : r ∈ node.sqlRefs)
    (hu : ∀ x, g.resolve r = some x → x = n ∨ x ∉ node.declaredDeps) : (step sha i).EndsWith 3 := by
  refine step_dependencies_refused sha i g target closure hr (Bool.eq_false_iff.2 fun h => ?_)
  obtain ⟨node', hf', -, h1, -⟩ := Dependency.checkClosure_refs g target closure h n hn
  cases hf.symm.trans hf'
  obtain ⟨x, h2, h3, h4⟩ := h1 r hm
  exact (hu x h2).elim h3 fun h => h h4

end Flowtract.Translate
