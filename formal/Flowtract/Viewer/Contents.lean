import Flowtract.Viewer.Behaviour

/-!
# Flowtract.Viewer.Contents — that every page shows what its address names, with its own states and tables

About the functions the module of the page runs. A theorem of `Flowtract.Viewer.Screen` or of this file says that something is in
sight of a page (`Has`); `App.Screen` carries it to what the browser holds.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

/-! ## The page of an address -/

/-- 題名: アドレスが名指しする要件・違い・宣言・一覧のページになり、ほかのもののページにはならない

意味: 要件の番号を持つアドレスは、カタログのその番号の要件のページを、宣言の名前を持つアドレスは、その名前の宣言のページを開く。

変数:
* `c` — ページを作る内容
* `n` — カタログの中での要件の番号
* `r` — その番号の要件
* `cond` — アドレスが指す条件の番号
* `D` — 比較対象との差分
* `name` — 宣言の名前
* `s` — 概要のどこから読み始めるか -/
theorem address_shows (c : Ctx) (n : Nat) (r : Req) (cond : Option Nat) (D : Delta) (name : String) (s : Spot) :
    (c.P.reqs[n]? = some r → (c.content (.req n cond)).2 = c.reqPage r cond) ∧
    (c.P.reqs[n]? = some r → c.P.delta = some D → (c.content (.change n)).2 = reqDiffPage c D r) ∧
    (c.P.delta = some D → (c.content .diff).2 = diffPage c D) ∧
    (c.content (.decl name)).2 = c.declPage name ∧ (c.content (.overview s)).2 = c.projectPage ∧
    (c.content .reqs).2 = reqsPage c.P (c.kept ONLY) := by
  refine ⟨fun h => ?_, fun h hd => ?_, fun hd => ?_, rfl, rfl, rfl⟩
  · simp only [Ctx.content, h]
  · simp only [Ctx.content, h, hd]
  · simp only [Ctx.content, hd]

/-- 題名: カタログの要件には、並んでいる順の番号が付いていて、一覧や目的ツリーのリンクが持つ番号は、その要件のものである

変数:
* `id` — プロジェクト
* `cat` — カタログ
* `readings` — 読み下しの語彙
* `results` — 保存した検証結果
* `diff` — 比較対象との差分
* `i` — 位置
* `r` — その位置の要件 -/
theorem requirements_numbered (id : String) (cat : Json) (readings results diff : Option Json) (i : Nat) (r : Req)
    (h : (Project.of id cat readings results diff).reqs[i]? = some r) : r.n = i := by
  simp only [Project.of, List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨⟨x, n⟩, hx, rfl⟩ := h
  have := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_getElem? hx)
  rw [List.getElem?_zipIdx] at hx
  simp only [Option.map_eq_some_iff] at hx
  obtain ⟨_, _, he⟩ := hx
  simpa using (congrArg Prod.snd he).symm

/-- 題名: 要件のページの見出しには、その要件自身の識別子と題名がある

変数:
* `c` — ページを作る内容
* `r` — 要件
* `chosen` — アドレスが指す条件の番号
* `y` — 題名の文の一部 -/
theorem own_title (c : Ctx) (r : Req) (chosen : Option Nat) :
    (isCommon r.item = false → Says (c.reqPage r chosen) (J.s r.item "id")) ∧
    ∀ y ∈ tx (J.s r.item "title"), Has (c.reqPage r chosen) y := by
  have hh : ∀ {x : Node} {ks : H}, Has (el .h1 (when (!isCommon r.item) [el .span [.text (J.s r.item "id")] "rid"]
      ++ orNone (tx (J.s r.item "title")) "題名が書かれていない" ++ commonMark r.item)) x → Has (c.reqPage r chosen) x := by
    intro x _ hx
    unfold Ctx.reqPage; dsimp only
    refine has_el ?_ hx
    iterate 11 refine List.mem_append_left _ ?_
    exact .tail _ (.head _)
  refine ⟨fun hc => hh (ks := []) ?_, fun y hy => hh (ks := []) ?_⟩
  · refine has_el (k := el .span [.text (J.s r.item "id")] "rid") (List.mem_append_left _ (List.mem_append_left _ ?_)) (has_el (.head _) (has_text _))
    simp only [when, hc, Bool.not_false, ite_true]; exact .head _
  · refine has_el (List.mem_append_left _ (List.mem_append_right _ ?_)) (tx_seen _ y hy)
    unfold orNone; split
    · rename_i he; rw [List.isEmpty_iff.mp he] at hy; simp at hy
    · exact hy

/-! ## The state beside a condition, a proposition, a requirement -/

theorem find_of {α : Type} {p : α → Bool} {xs : List α} {x : α} (h : xs.find? p = some x) : x ∈ xs ∧ p x = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

/-- 題名: 条件や命題の横に示す状況は、保存した結果が、その要件のその位置の条件・命題について記録したものである

意味: 隣の条件や、同じ条件の別の命題の状況を示すことはない。命題は、位置だけでなく識別子も一致するときに限って状況を示す。

変数:
* `P` — プロジェクト
* `r` — 要件
* `i` — 条件の位置
* `j` — 条件の中での命題の位置
* `s` — 示す状況の記録
* `t` — 要件についての記録 -/
theorem states_own (P : Project) (r : Req) (i j : Nat) :
    (∀ s, condStatus P r i = some s → J.n s "index" = i + 1 ∧
      ∃ t, P.reqStatus[stKey r.item]? = some t ∧ s ∈ J.l t "conditions") ∧
    ∀ s, propStatus P r i j = some s → J.n s "position" = j + 1 ∧
      ∃ x cs, propOf ((parts r).getD i .null) j = some x ∧ J.s s "id" = J.s x "id" ∧
        condStatus P r i = some cs ∧ s ∈ J.l cs "propositions" := by
  constructor
  · intro s h
    simp only [condStatus, Bool.false_eq_true, ite_false, Option.bind_eq_some_iff] at h
    obtain ⟨t, ht, h⟩ := h
    obtain ⟨hm, hi⟩ := find_of h
    exact ⟨by simpa using hi, t, ht, hm⟩
  · intro s h
    simp only [propStatus, bind, Option.bind_eq_some_iff] at h
    obtain ⟨cs, hc, x, hx, y, hy, h⟩ := h
    split at h
    · rename_i he
      obtain rfl := Option.some.inj h
      obtain ⟨hm, hp⟩ := find_of hy
      exact ⟨by simpa using hp, x, cs, hx, by simpa using he, hc, hm⟩
    · simp at h

theorem prop_state_block (c : Ctx) (k name : String) (q : PropOf) (d s : Json) (of' : String) (hd : c.decl name = .ok (some d))
    (hr : ∃ r, c.reading name = .ok r) (hg : ∃ g, c.leanSegs (J.get (J.get d "pp") "signature") = .ok g)
    (hq : q.state = some (s, of')) (ho : q.only = false) (ht : q.titled = false) :
    Has (c.propBlock k name q) (stWord (signOf s) of') := by
  obtain ⟨r, hr⟩ := hr; obtain ⟨g, hg⟩ := hg
  unfold Ctx.propBlock
  simp only [hd, hr, hg, wait, bind, Except.bind, pure, Except.pure, hq, ho, ht, when, Bool.not_false, ite_true]
  refine has_el (k := ?k) ?m ?x (by cases q.run <;> rfl)
  case m =>
    repeat refine List.mem_append_left _ ?_
    exact .head _
  case x => exact has_el (.tail _ (.head _)) (.here _ rfl)

/-! ### The propositions of a condition, on the page of its requirement -/

theorem find_zip {α β : Type} (g : α × Nat → Option (Nat × β)) (hg : ∀ y k v, g (y, k) = some v → v.1 = k) (x : α) (j : Nat) (b : Nat × β)
    (hb : g (x, j) = some b) : ∀ (xs : List α) (m : Nat), m ≤ j → xs[j - m]? = some x →
      ((xs.zipIdx m).filterMap g).find? (·.1 == j) = some b
  | [], _, _, h => by simp at h
  | y :: ys, m, hm, h => by
    by_cases he : m = j
    · subst he
      simp at h; subst h
      have := hg _ _ _ hb
      simp [List.zipIdx_cons, hb, this]
    · have ih := find_zip g hg x j b hb ys (m + 1) (by omega) (by
        rw [show j - m = (j - (m + 1)) + 1 from by omega] at h; simpa using h)
      simp only [List.zipIdx_cons, List.filterMap_cons]
      cases hy : g (y, m) with
      | none => exact ih
      | some v => have := hg _ _ _ hy; simp only [List.find?_cons, this, beq_eq_false_iff_ne.mpr he]; exact ih

/-- What stands in a condition for a proposition of it: its block, or the row that opens it. -/
theorem proposition_at (c : Ctx) (r : Req) (i : Nat) (x : Json) (folded opened : Bool) (common : List String) (sr : Json)
    (j : Nat) (dg : String) (s : Json) (h : (condStatements r x)[j]? = some (dg, some s)) (ha : J.has s "available" = true) :
    let many : Bool := (condStatements r x).length > 2
    let q : PropOf := { prop := propOf x j, titled := many || folded, only := (condStatements r x).length == 1, result := sr, common := common
                        state := (propStatus c.P r i j).map fun s => (s, ofProp r.item i j)
                        run := if isCommon r.item then some (J.s r.item "target") else none
                        condition := tx (J.s x "title") }
    (if !many && !folded then c.propBlock (propKey i j) (J.s s "name") q
      else block (propKey i j) (c.isOpen (propKey i j) (opened && j == 0)) false
        ([el .span (wait do return [propTitle (J.s s "name") (← c.decl (J.s s "name"))]) "pt", " "] ++ match propStatus c.P r i j with
          | some s => [stWord (signOf s) (ofProp r.item i j)] | none => [])
        (fun _ => [c.propBlock (propKey i j) (J.s s "name") q]) "pw" [.id (propKey i j)]) ∈ c.propositions r i x folded opened common sr := by
  intro many q
  unfold Ctx.propositions; dsimp only
  refine List.mem_append_right _ (List.mem_map.mpr ⟨((dg, some s), j), List.mem_zipIdx_iff_getElem?.mpr h, ?_⟩)
  have hf := find_zip (fun (x : (String × Option Json) × Nat) => x.1.2.bind fun s => if J.has s "available" then some (x.2, J.s s "name") else none)
    (by intro y k v hv
        simp only [Option.bind_eq_some_iff] at hv; obtain ⟨_, _, hv⟩ := hv
        split at hv <;> simp at hv; rw [← hv]) (dg, some s) j (j, J.s s "name") (by simp [ha]) (condStatements r x) 0 (Nat.zero_le _) (by simpa using h)
  dsimp only at hf ⊢
  rw [hf]; rfl

theorem propBlock_seen (c : Ctx) (k name : String) (q : PropOf) : Has (c.propBlock k name q) (c.propBlock k name q) :=
  .here _ (by unfold Ctx.propBlock; cases q.run <;> rfl)

/-- What stands in an open condition for its propositions is on the page of the requirement. -/
theorem condition_open (c : Ctx) (r : Req) (chosen : Option Nat) (i : Nat) (x : Json) (h : (parts r)[i]? = some x)
    (ho : (parts r).length ≤ MANY ∨ c.isOpen (condKey i) (chosen == some (i + 1)) = true) :
    ∃ common, ∀ n ∈ c.propositions r i x (decide ((parts r).length > MANY)) true common (resultFor c.P (J.s r.item "target")),
      ∀ y, Has n y → Has (c.reqPage r chosen) y := by
  refine ⟨commonOf r.item, fun n hn y hy => ?_⟩
  have hp : Has (c.reqPage r chosen) (c.condition r i x (decide ((parts r).length > MANY)) chosen (commonOf r.item) (resultFor c.P (J.s r.item "target"))
      (if J.s r.item "target" = "" then none else c.P.targetStatus[J.s r.item "target"]?)) := by
    unfold Ctx.reqPage; dsimp only
    refine has_el ?_ (condition_seen c r i x _ chosen _ _ _)
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(x, i), ?_, rfl⟩))))
    exact List.mem_zipIdx_iff_getElem?.mpr h
  refine hp.trans ?_
  have ho : (!decide ((parts r).length > MANY) || c.isOpen (condKey i) (chosen == some (i + 1))) = true := by
    rcases ho with ho | ho <;> simp [ho]
  generalize decide ((parts r).length > MANY) = folded at hn ho ⊢
  unfold Ctx.condition; dsimp only
  rw [ho]
  cases folded
  · refine has_el (.tail _ ?_) hy
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hn)))
  · exact has_el (.head _) (block_body rfl (List.mem_append_left _ (List.mem_append_right _ hn)) hy)

theorem block_words (c : Ctx) (r : Req) (i j : Nat) (st : Json) (hs : propStatus c.P r i j = some st) (t : Node) (o : Bool) (f : Unit → H) :
    Has (block (propKey i j) o false ([t, " "] ++ match propStatus c.P r i j with
      | some s => [stWord (signOf s) (ofProp r.item i j)] | none => []) f "pw" [.id (propKey i j)]) (stWord (signOf st) (ofProp r.item i j)) := by
  rw [hs]; exact block_head (.tail _ (.tail _ (.head _))) (.here _ rfl)

/-- 題名: 命題が 2 つ以上ある条件を開くと、どの命題にも、その命題自身の証明状況が見える

意味: 命題が 1 つの条件では、命題の状況は条件の状況と同じなので、条件の横にだけ示す。命題の宣言を読み込むまでは「…」と示す所がある。

変数:
* `c` — ページを作る内容
* `r` — 要件
* `chosen` — アドレスが指す条件の番号
* `i` — 条件の位置
* `x` — 条件
* `j` — 条件の中での命題の位置
* `dg` — 命題の識別子
* `s` — 命題の宣言の項目
* `st` — 命題の状況の記録
* `d` — 命題の宣言 -/
theorem proposition_state (c : Ctx) (r : Req) (chosen : Option Nat) (i : Nat) (x : Json) (h : (parts r)[i]? = some x)
    (ho : (parts r).length ≤ MANY ∨ c.isOpen (condKey i) (chosen == some (i + 1)) = true)
    (j : Nat) (dg : String) (s : Json) (hj : (condStatements r x)[j]? = some (dg, some s)) (ha : J.has s "available" = true)
    (h2 : 2 ≤ (condStatements r x).length) (st : Json) (hs : propStatus c.P r i j = some st)
    (d : Json) (hd : c.decl (J.s s "name") = .ok (some d)) (hr : ∃ r, c.reading (J.s s "name") = .ok r)
    (hg : ∃ g, c.leanSegs (J.get (J.get d "pp") "signature") = .ok g) :
    Has (c.reqPage r chosen) (stWord (signOf st) (ofProp r.item i j)) := by
  obtain ⟨common, hp⟩ := condition_open c r chosen i x h ho
  have hm := proposition_at c r i x (decide ((parts r).length > MANY)) true common (resultFor c.P (J.s r.item "target")) j dg s hj ha
  refine hp _ hm _ ?_
  split
  · rename_i hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
    exact prop_state_block c _ _ _ d st _ hd hr hg (by simp [hs]) (by simp; omega) (by simp only [hf.1, hf.2]; rfl)
  · exact block_words c r i j st hs _ _ _

/-- 題名: 開いている条件の中の開いている命題には、その命題の本体が、その命題自身の状況と、その検証対象の検証結果と、その条件の文から作られて見えている

変数:
* `c` — ページを作る内容
* `r` — 要件
* `chosen` — アドレスが指す条件の番号
* `i` — 条件の位置
* `x` — 条件
* `j` — 条件の中での命題の位置
* `dg` — 命題の識別子
* `s` — 命題の宣言の項目
* `q` — 命題を示すための情報 -/
theorem proposition_there (c : Ctx) (r : Req) (chosen : Option Nat) (i : Nat) (x : Json) (h : (parts r)[i]? = some x)
    (ho : (parts r).length ≤ MANY ∨ c.isOpen (condKey i) (chosen == some (i + 1)) = true)
    (j : Nat) (dg : String) (s : Json) (hj : (condStatements r x)[j]? = some (dg, some s)) (ha : J.has s "available" = true)
    (hb : ((condStatements r x).length ≤ 2 ∧ (parts r).length ≤ MANY) ∨ c.isOpen (propKey i j) (j == 0) = true) :
    ∃ q : PropOf, Has (c.reqPage r chosen) (c.propBlock (propKey i j) (J.s s "name") q) ∧ q.prop = propOf x j ∧
      q.state = (propStatus c.P r i j).map (fun s => (s, ofProp r.item i j)) ∧ q.result = resultFor c.P (J.s r.item "target") ∧ q.condition = tx (J.s x "title") := by
  obtain ⟨common, hp⟩ := condition_open c r chosen i x h ho
  have hm := proposition_at c r i x (decide ((parts r).length > MANY)) true common (resultFor c.P (J.s r.item "target")) j dg s hj ha
  refine ⟨{ prop := propOf x j, titled := decide ((condStatements r x).length > 2) || decide ((parts r).length > MANY)
            only := (condStatements r x).length == 1, result := resultFor c.P (J.s r.item "target"), common := common
            state := (propStatus c.P r i j).map fun s => (s, ofProp r.item i j)
            run := if isCommon r.item then some (J.s r.item "target") else none
            condition := tx (J.s x "title") }, hp _ hm _ ?_, rfl, rfl, rfl, rfl⟩
  split
  · exact propBlock_seen _ _ _ _
  · rename_i hf
    refine block_body ?_ (.head _) (propBlock_seen _ _ _ _)
    rcases hb with hb | hb
    · exact absurd (by simp [hb.1, hb.2]) hf
    · simpa using hb

end Flowtract.Viewer
