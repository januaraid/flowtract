import Flowtract.GoogleSql.Tree.Script.Zoned
import Flowtract.GoogleSql.Tree.Say.Created
import Flowtract.GoogleSql.Tree.Say.Reads

/-!
# Flowtract.GoogleSql.Tree.Say.Stated — what is written anew in an answer before it is read

Before an answer is read, `Tree.stated` changes it on purpose at a few kinds of places. They are no reading but a conversion, so they do not belong to what
the answer says; here they are listed one by one (`Restated`), and it is proved that nothing else of the answer is changed (`stated_rewritten`).
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

/-- 意味: 解析器の答えのメッセージ 1 つを、読む前に書き直すこと。`sql` は解析した文。書き直すのは、次の所だけである。

* `constant` — 1 つの文字列 `b` として書かれた TIMESTAMP の定数 `l`。解析器の計算した値の代わりに、同じ文字列を、時間帯が無ければ UTC として読む関数の呼び出しにする
* `zone` — 既定の時間帯 `@@time_zone`。解析器に知らせるシステム変数は、これだけである。`SET` の無い文では UTC なので、その文字列にする
* `past` — `FOR SYSTEM_TIME AS OF` の時点の式。この句だけにある既定の時間帯で計算する式にする（`pastExpr`）
* `hidden` — 列の型の TIMESTAMP。値の意味を持たない列であることを表す、解析器に無い型にする。その列を読む文は、読み取りが断る
* `partition` — CREATE TABLE の `PARTITION BY` の式。既定の時間帯によらず UTC で計算する式にする。問い合わせには、この項目が無い
* `beside` — 答えに Flowtract が添えた、構文木の印。答えではないので、除く -/
inductive Restated (sql : String) : Msg → Msg → Prop where
  | constant {l : Msg} {b : List Char} {safe : Bool} : stampText sql l = some (b, safe) →
      Restated sql (exprMsg "resolved_literal_node" l)
        (callMsg zonedText [simpleMsg "STRING", simpleMsg "STRING"] [textMsg (String.ofList b), textMsg "UTC"] (simpleMsg "TIMESTAMP") safe)
  | zone (vs : List Val) : Restated sql (.mk "googlesql.AnyResolvedExprProto" [("resolved_system_variable_node", vs)]) (textMsg "UTC")
  | past (fs : List (String × List Val)) : Restated sql (.mk "googlesql.ResolvedTableScanProto" fs) (.mk "googlesql.ResolvedTableScanProto" (fs.map fun f =>
      if f.1 = "for_system_time_expr" then (f.1, f.2.map fun | .msg e => .msg (pastExpr sql false e) | v => v) else f))
  | hidden (fs : List (String × List Val)) : Restated sql (.mk "googlesql.ResolvedColumnProto" fs) (.mk "googlesql.ResolvedColumnProto" (fs.map fun f =>
      if f.1 = "type" then (f.1, finerV f.2) else f))
  | partition (t : String) (fs : List (String × List Val)) : t = "googlesql.ResolvedCreateTableStmtProto" ∨ t = "googlesql.ResolvedCreateTableAsSelectStmtBaseProto" →
      Restated sql (.mk t fs) (.mk t (fs.map fun f => if f.1 = "partition_by_list" then (f.1, f.2.map fun | .msg e => .msg (inZone (textMsg "UTC") e) | v => v) else f))
  | beside (t : String) (fs : List (String × List Val)) : Restated sql (.mk t fs) (.mk t (fs.filter (·.1 != syntaxField)))

/-- 意味: `m'` が、`m` の中の、どの深さかのメッセージを、何度か `Restated` のとおりに書き直したものであること。ほかの所は変わらない。 -/
inductive Rewritten (sql : String) : Msg → Msg → Prop where
  | same (m : Msg) : Rewritten sql m m
  | here {m m' : Msg} : Restated sql m m' → Rewritten sql m m'
  | inside {t f : String} {pre post : List (String × List Val)} {vpre vpost : List Val} {m m' : Msg} : Rewritten sql m m' →
      Rewritten sql (.mk t (pre ++ (f, vpre ++ .msg m :: vpost) :: post)) (.mk t (pre ++ (f, vpre ++ .msg m' :: vpost) :: post))
  | more {m m' m'' : Msg} : Rewritten sql m m' → Rewritten sql m' m'' → Rewritten sql m m''

variable {sql : String}

/-! ## Nothing else is changed -/

mutual
theorem mapUnless_rewritten {skip : Msg → Bool} {f : Msg → Msg} (hf : ∀ m, Rewritten sql m (f m)) : ∀ m, Rewritten sql m (mapUnless skip f m)
  | .mk t fs => by
    rw [mapUnless]
    split
    · exact .same _
    · exact .more (mapUnlessF_rewritten hf t [] fs) (hf _)
theorem mapUnlessF_rewritten {skip : Msg → Bool} {f : Msg → Msg} (hf : ∀ m, Rewritten sql m (f m)) (t : String) (pre : List (String × List Val)) :
    ∀ fs, Rewritten sql (.mk t (pre ++ fs)) (.mk t (pre ++ mapUnlessF skip f fs))
  | [] => .same _
  | (g, vs) :: rest => by
    have h := mapUnlessF_rewritten (skip := skip) hf t (pre ++ [(g, mapUnlessV skip f vs)]) rest
    simp only [List.append_assoc, List.singleton_append] at h
    exact .more (mapUnlessV_rewritten hf t g pre rest [] vs) h
theorem mapUnlessV_rewritten {skip : Msg → Bool} {f : Msg → Msg} (hf : ∀ m, Rewritten sql m (f m)) (t g : String) (pre post : List (String × List Val)) (vpre : List Val) :
    ∀ vs, Rewritten sql (.mk t (pre ++ (g, vpre ++ vs) :: post)) (.mk t (pre ++ (g, vpre ++ mapUnlessV skip f vs) :: post))
  | [] => .same _
  | .msg m :: vs => by
    have h := mapUnlessV_rewritten (skip := skip) hf t g pre post (vpre ++ [.msg (mapUnless skip f m)]) vs
    simp only [List.append_assoc, List.singleton_append] at h
    exact .more (.inside (mapUnless_rewritten hf m)) h
  | .int x :: vs => by
    have h := mapUnlessV_rewritten (skip := skip) hf t g pre post (vpre ++ [.int x]) vs
    simp only [List.append_assoc, List.singleton_append] at h
    exact h
  | .nat x :: vs => by
    have h := mapUnlessV_rewritten (skip := skip) hf t g pre post (vpre ++ [.nat x]) vs
    simp only [List.append_assoc, List.singleton_append] at h
    exact h
  | .bool x :: vs => by
    have h := mapUnlessV_rewritten (skip := skip) hf t g pre post (vpre ++ [.bool x]) vs
    simp only [List.append_assoc, List.singleton_append] at h
    exact h
  | .enum x :: vs => by
    have h := mapUnlessV_rewritten (skip := skip) hf t g pre post (vpre ++ [.enum x]) vs
    simp only [List.append_assoc, List.singleton_append] at h
    exact h
  | .str x :: vs => by
    have h := mapUnlessV_rewritten (skip := skip) hf t g pre post (vpre ++ [.str x]) vs
    simp only [List.append_assoc, List.singleton_append] at h
    exact h
  | .bytes x :: vs => by
    have h := mapUnlessV_rewritten (skip := skip) hf t g pre post (vpre ++ [.bytes x]) vs
    simp only [List.append_assoc, List.singleton_append] at h
    exact h
  | .float x :: vs => by
    have h := mapUnlessV_rewritten (skip := skip) hf t g pre post (vpre ++ [.float x]) vs
    simp only [List.append_assoc, List.singleton_append] at h
    exact h
  | .double x :: vs => by
    have h := mapUnlessV_rewritten (skip := skip) hf t g pre post (vpre ++ [.double x]) vs
    simp only [List.append_assoc, List.singleton_append] at h
    exact h
end

theorem statedExpr_rewritten (m : Msg) : Rewritten sql m (statedExpr sql false m) := by
  unfold statedExpr
  split
  · split
    · rename_i h
      dsimp only
      split
      · rename_i h; cases h
      split
      · exact .here (.constant h)
      · exact .same _
    · exact .same _
  · exact .here (.zone _)
  · exact .same _

theorem statedMsg_rewritten (m : Msg) : Rewritten sql m (statedMsg sql false m) := by
  unfold statedMsg
  split
  · exact .here (.past _)
  · split
    · rename_i h
      exact .here (.partition _ _ (by simpa [createTableTypes] using h))
    · exact statedExpr_rewritten _

theorem blinded_rewritten (blind : String → List Nat) (m : Msg) : Rewritten sql m (blinded blind m) := by
  unfold blinded
  split
  · exact .same _
  · refine mapUnless_rewritten (fun m => ?_) m
    unfold blindColumn
    split
    · split
      · exact .here (.hidden _)
      · exact .same _
    · exact .same _

/-- 題名: 読む前に書き直した答えは、解析器の答えを、一覧にある所だけ書き直したものに、添えた印を戻したものである

変数:
* `blind` — テーブルの、値の意味を持たない列の位置
* `sql` — 解析した文
* `m` — 解析器の答え -/
theorem stated_rewritten (blind : String → List Nat) (sql : String) (m : Msg) :
    ∃ y, Rewritten sql m y ∧ (stated blind sql false m = y ∨ stated blind sql false m = .mk y.type (y.fields ++ (m.get? syntaxField).toList.map (syntaxField, ·))) := by
  unfold stated
  split
  · refine ⟨_, ?_, .inr rfl⟩
    obtain ⟨t, fs⟩ := m
    exact .more (.more (.here (.beside t fs)) (mapUnless_rewritten statedMsg_rewritten _)) (blinded_rewritten blind _)
  · exact ⟨m, .same m, .inl rfl⟩

/-! ## What is compared does not see the marks -/

theorem dropFieldsF_append : ∀ (fs : List (String × List Val)) (o : Option (List Val)), leftOut.dropFieldsF (fs ++ o.toList.map (syntaxField, ·)) = leftOut.dropFieldsF fs
  | [], none => rfl
  | [], some vs => by simp [Omitted.dropFieldsF, leftOut_named]
  | (f, vs) :: rest, o => by simp only [List.cons_append, Omitted.dropFieldsF, dropFieldsF_append rest o]

/-- The marks of the syntax tree are not compared. -/
theorem says_beside {y : Msg} {o : Option (List Val)} {s : Stmt} (h : Says leftOut (.mk y.type (y.fields ++ o.toList.map (syntaxField, ·))) s) : Says leftOut y s := by
  obtain ⟨t, fs⟩ := y
  unfold Says Omitted.compared at h ⊢
  rw [← h]
  simp only [Omitted.dropFields]
  rw [show (Msg.mk t fs).fields = fs from rfl, dropFieldsF_append]
  rfl

/-! ## A statement that creates a table stays one -/

/-- 意味: メッセージの項目 `path` を順にたどれること。同じ名前の項目や値が、いくつあってもよい。 -/
def Along : List String → Msg → Prop
  | [], _ => True
  | p :: ps, .mk _ fs => ∃ f ∈ fs, f.1 = p ∧ ∃ x, Val.msg x ∈ f.2 ∧ Along ps x

/-- The fields the reader writes anew. -/
def writtenAnew : List String := ["resolved_literal_node", "resolved_system_variable_node", "for_system_time_expr", "type", "partition_by_list", syntaxField]

theorem has_map {p : String} {ps : List String} {t : String} {fs : List (String × List Val)} {g : String × List Val → String × List Val} (hg : ∀ f, f.1 = p → g f = f)
    (h : Along (p :: ps) (.mk t fs)) : Along (p :: ps) (.mk t (fs.map g)) := by
  obtain ⟨f, hf, hp, h⟩ := h
  exact ⟨f, List.mem_map.2 ⟨f, hf, hg f hp⟩, hp, h⟩

theorem Restated.has {m m' : Msg} (h : Restated sql m m') : ∀ {ps : List String}, (∀ p ∈ ps, p ∉ writtenAnew) → Along ps m → Along ps m'
  | [], _, _ => trivial
  | p :: ps, hp, hh => by
    have hp := hp p (.head _)
    simp only [writtenAnew, List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    cases h with
    | constant => obtain ⟨f, hf, e, -⟩ := hh; cases List.mem_singleton.1 hf; exact absurd e.symm h1
    | zone => obtain ⟨f, hf, e, -⟩ := hh; cases List.mem_singleton.1 hf; exact absurd e.symm h2
    | past => exact has_map (fun f e => ite_eq_right (e ▸ h3)) hh
    | hidden => exact has_map (fun f e => ite_eq_right (e ▸ h4)) hh
    | partition => exact has_map (fun f e => ite_eq_right (e ▸ h5)) hh
    | beside =>
      obtain ⟨f, hf, e, hh⟩ := hh
      exact ⟨f, List.mem_filter.2 ⟨hf, by simpa using e ▸ h6⟩, e, hh⟩

theorem Rewritten.has {m m' : Msg} (h : Rewritten sql m m') : ∀ {ps : List String}, (∀ p ∈ ps, p ∉ writtenAnew) → Along ps m → Along ps m' := by
  induction h with
  | same => exact fun _ h => h
  | here h => exact h.has
  | more _ _ ih ih' => exact fun hp h => ih' hp (ih hp h)
  | @inside t f pre post vpre vpost m m' _ ih =>
    intro ps hp h
    cases ps with
    | nil => trivial
    | cons p ps =>
      obtain ⟨g, hg, e, x, hx, h⟩ := h
      rcases List.mem_append.1 hg with hg | hg
      · exact ⟨g, List.mem_append_left _ hg, e, x, hx, h⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · refine ⟨_, List.mem_append_right _ (.head _), e, ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact ⟨x, List.mem_append_left _ hx, h⟩
        rcases List.mem_cons.1 hx with hx | hx
        · cases hx
          exact ⟨m', List.mem_append_right _ (.head _), ih (fun q hq => hp q (.tail _ hq)) h⟩
        · exact ⟨x, List.mem_append_right _ (.tail _ hx), h⟩
      · exact ⟨g, List.mem_append_right _ (.tail _ hg), e, x, hx, h⟩

/-- 意味: 文 `sql` への解析器の答え `m` が、問い合わせ `q` を言うこと。`m` か、`m` がテーブルを作る文の答えならその中の問い合わせ（`AsksFor`）が、一覧にある所を書き直して
（`Rewritten`）、公式のノード、項目、列挙の名前で述べたとおりに（`Says`）、`q` を言う。`q` のうち答えの言わない部分は、どれも、その定義が答えの言う部分から作るものである（`Stmt.Written`）。
`vol` は、同じ引数に違う値を返しうる関数。 -/
def AnswerSays (vol : Option (Fn → Bool)) (sql : String) (m : Msg) (q : Stmt) : Prop := ∃ y y', AsksFor m y ∧ Rewritten sql y y' ∧ Says leftOut y' q ∧ q.Written vol

/-- Neither what is left out by name nor what is left out by its value can take a field away that no list names. -/
theorem has_unplaced : ∀ {ps : List String} {m : Msg}, (∀ p ∈ ps, leftOut.named p = false ∧ p ≠ "parent") → Along ps m → Along ps (unplaced m)
  | [], _, _, _ => trivial
  | p :: ps, .mk t fs, hp, ⟨(f, vs), hf, e, x, hx, h⟩ => by
    cases e
    obtain ⟨h1, h2⟩ := hp f (.head _)
    rw [leftOut_named] at h1
    have hv : ∀ {vs : List Val}, Val.msg x ∈ vs → Val.msg (unplaced x) ∈ unplacedV vs := fun {vs} hx => by
      induction vs with
      | nil => cases hx
      | cons v vs ih =>
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact .head _
        · cases v <;> exact .tail _ (ih hx')
    have hf : ∀ {fs : List (String × List Val)}, (f, vs) ∈ fs → (f, unplacedV vs) ∈ unplacedF fs := fun {fs} hf => by
      induction fs with
      | nil => cases hf
      | cons g fs ih =>
        rcases List.mem_cons.1 hf with rfl | hf'
        · rw [unplacedF, h1]; simp [h2]
        · obtain ⟨g, us⟩ := g
          rw [unplacedF]
          split
          · exact ih hf'
          · exact .tail _ (ih hf')
    exact ⟨_, hf ‹_›, rfl, _, hv hx, has_unplaced (fun q hq => hp q (.tail _ hq)) h⟩

theorem has_erased : ∀ {ps : List String} {m : Msg}, (∀ p ∈ ps, ∀ d ∈ defaults, d.2.1 ≠ p) → Along ps m → Along ps (eraseMsg m)
  | [], _, _, _ => trivial
  | p :: ps, .mk t fs, hp, ⟨(f, vs), hf, e, x, hx, h⟩ => by
    cases e
    have hd : defaultOf t f = none := by
      cases h : defaultOf t f with
      | none => rfl
      | some v => obtain ⟨d, hd, -, e, -⟩ := defaultOf_iff.1 h; exact absurd e (hp f (.head _) d hd)
    have hv : ∀ {vs : List Val}, Val.msg x ∈ vs → Val.msg (eraseMsg x) ∈ eraseVals vs := fun {vs} hx => by
      induction vs with
      | nil => cases hx
      | cons v vs ih =>
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact .head _
        · exact .tail _ (ih hx')
    have hf : ∀ {fs : List (String × List Val)}, (f, vs) ∈ fs → (f, eraseVals vs) ∈ eraseFields t fs := fun {fs} hf => by
      induction fs with
      | nil => cases hf
      | cons g fs ih =>
        rcases List.mem_cons.1 hf with rfl | hf'
        · rw [eraseFields, hd]; exact .head _
        · obtain ⟨g, us⟩ := g
          rw [eraseFields]
          split
          · exact ih hf'
          · exact .tail _ (ih hf')
    exact ⟨_, hf ‹_›, rfl, _, hv hx, has_erased (fun q hq => hp q (.tail _ hq)) h⟩

/-- What says a query is no statement that creates something. -/
theorem says_query {y : Msg} {s : Stmt} (h : Says leftOut y s) : ¬ Along ["resolved_statement", "resolved_create_statement_node"] y := by
  intro hh
  have hh := has_erased (by decide +kernel) (has_unplaced (by decide +kernel) hh)
  unfold Says at h
  rw [← compared_eq, h] at hh
  obtain ⟨f, hf, -, x, hx, hh⟩ := hh
  cases List.mem_singleton.1 hf
  cases List.mem_singleton.1 hx
  obtain ⟨g, hg, e, -⟩ := hh
  cases List.mem_singleton.1 hg
  exact absurd (show "resolved_query_stmt_node" = "resolved_create_statement_node" from e) (by decide)

/-- An option of the statement stands in a statement that creates something. -/
theorem has_of_folded : ∀ {ps : List String} {ms : List Msg} {x : Msg}, x ∈ ps.foldl (fun ms p => ms.flatMap (msgsOf p)) ms → ∃ m ∈ ms, Along ps m
  | [], _, x, h => ⟨x, h, trivial⟩
  | p :: ps, ms, x, h => by
    obtain ⟨y, hy, h⟩ := has_of_folded (ps := ps) h
    obtain ⟨⟨t, fs⟩, hm, hy⟩ := List.mem_flatMap.1 hy
    refine ⟨_, hm, ?_⟩
    unfold msgsOf Msg.get? at hy
    cases hl : fs.lookup p with
    | none => rw [show (Msg.mk t fs).fields = fs from rfl, hl] at hy; cases hy
    | some vs =>
      rw [show (Msg.mk t fs).fields = fs from rfl, hl] at hy
      obtain ⟨v, hv, e⟩ := List.mem_filterMap.1 hy
      refine ⟨(p, vs), ?_, rfl, y, ?_, h⟩
      · obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.1 hl
        rw [e]; exact List.mem_append_right _ (.head _)
      · cases v <;> cases e; exact hv

theorem Along.start : ∀ {ps qs : List String} {m : Msg}, Along (ps ++ qs) m → Along ps m
  | [], _, _, _ => trivial
  | _ :: _, _, .mk _ _, ⟨f, hf, e, x, hx, h⟩ => ⟨f, hf, e, x, hx, h.start⟩

/-- Changing what is below a path leaves the path. -/
theorem has_mapAt {g : Msg → Msg} : ∀ {ps qs : List String} {m : Msg}, Along (ps ++ qs) m → Along ps (mapAt g (ps ++ qs) m)
  | [], _, _, _ => trivial
  | p :: ps, qs, .mk t fs, ⟨(f, vs), hf, e, x, hx, h⟩ => by
    cases e
    rw [List.cons_append, mapAt]
    refine ⟨_, List.mem_map.2 ⟨_, hf, rfl⟩, by dsimp only; split <;> rfl, ?_⟩
    dsimp only
    rw [ite_eq_left rfl]
    dsimp only
    split
    · cases List.mem_singleton.1 hx
      exact ⟨_, .head _, has_mapAt h⟩
    · exact ⟨x, hx, h.start⟩

theorem filter_parent {g : String × List Val → String × List Val} (hg : ∀ x, (g x).1 = x.1) : ∀ fs : List (String × List Val),
    (fs.map fun x => if x.1 = "parent" then g x else x).filter (fun f => queryParts.contains f.1) = fs.filter fun f => queryParts.contains f.1
  | [] => rfl
  | f :: fs => by
    rw [List.map_cons, List.filter_cons, List.filter_cons, filter_parent hg fs]
    by_cases e : f.1 = "parent"
    · simp [e, hg, queryParts]
    · simp [e]

/-- What `createdQuery` takes out is the query of the statement, or the answer stays what it was, but for the options. -/
theorem createdQuery_asks (m : Msg) : AsksFor m (createdQuery m) ∨ createdQuery m = undecorated m ∧ hasOption "dbt_query" m = true := by
  have made {w : Msg} {t : String} {fs fs' : List (String × List Val)} (hw : w.type = m.type)
      (hu : Under createdPath m (.mk t fs')) (hq : fs.filter (fun f => queryParts.contains f.1) = fs'.filter fun f => queryParts.contains f.1)
      (hn : ∀ f ∈ fs', createdParts.contains f.1 || queryParts.contains f.1) (ht : ∀ f ∈ fs', f.1 ≠ "parent" → queryParts.contains f.1 = false → tablesOfV f.2 = []) :
      AsksFor m (.mk w.type (("resolved_statement", [.msg (.mk "googlesql.AnyResolvedStatementProto" [("resolved_query_stmt_node",
        [.msg (.mk "googlesql.ResolvedQueryStmtProto" (fs.filter fun f => queryParts.contains f.1))])])]) :: (w.get? syntaxField).toList.map (syntaxField, ·))) := by
    refine .inr ⟨t, fs', hu, fun f hf => ?_, fun f hf h => ?_, ?_⟩
    · simpa [createdParts, queryParts, besideQuery] using hn f hf
    · refine ht f hf ?_ ?_ <;> rcases h with h | h <;> rw [h] <;> decide
    · rw [hq]
      have : fs'.filter (fun f => queryParts.contains f.1) = fs'.filter fun f => decide (f.1 ∈ ["output_column_list", "is_value_table", "query"]) :=
        List.filter_congr fun _ _ => by simp [queryParts]
      rw [this]
      cases w.get? syntaxField <;> simp [syntaxField, Say.one, Say.any, Say.node, Msg.fields]
  by_cases ho : hasOption "dbt_query" m = true
  · unfold createdQuery
    rw [show uncompared m = undecorated m from ite_eq_left ho]
    dsimp only
    split
    · rename_i t fs ha
      split
      · rename_i hc
        simp only [Bool.and_eq_true, List.all_eq_true] at hc
        obtain ⟨⟨hn, -⟩, ht⟩ := hc
        obtain ⟨⟨t', fs'⟩, hu, e⟩ := alone_mapAt (ps := createdPath) (qs := ["parent"]) ha
        rw [mapAt] at e
        obtain ⟨rfl, rfl⟩ := Msg.mk.inj e
        refine .inl (made (by cases m; rfl) hu ?_ ?_ ?_)
        · refine filter_parent ?_ _; exact fun _ => rfl
        · intro f hf
          have := hn _ (List.mem_map.2 ⟨f, hf, rfl⟩)
          split at this <;> exact this
        · intro f hf e hq
          exact tablesOfF_nil ht f (List.mem_filter.2 ⟨List.mem_map.2 ⟨f, hf, ite_eq_right e⟩, by rw [hq]; rfl⟩)
      · exact .inr ⟨rfl, ho⟩
    · exact .inr ⟨rfl, ho⟩
  · left
    unfold createdQuery
    rw [show uncompared m = m from ite_eq_right ho]
    dsimp only
    split
    · rename_i t fs ha
      split
      · rename_i hc
        simp only [Bool.and_eq_true, List.all_eq_true] at hc
        exact made rfl (alone_under ha) rfl hc.1.1 fun f hf _ hq => tablesOfF_nil hc.2 f (List.mem_filter.2 ⟨hf, by rw [hq]; rfl⟩)
      · exact .inl rfl
    · exact .inl rfl

/-- 題名: 書き直してから問い合わせとして読めた答えは、その問い合わせを言う

変数:
* `env` — 読み取りが木の外に尋ねること
* `sql` — 解析した文
* `blind` — テーブルの、値の意味を持たない列の位置
* `m` — 解析器の答え
* `q` — 読んだ問い合わせ -/
theorem stated_says {env : Env} {sql : String} {blind : String → List Nat} {m : Msg} {q : Stmt} (h : read env sql (stated blind sql false (createdQuery m)) = .ok q) :
    AnswerSays env.varies sql m q := by
  have hs := read_says h
  have hw := read_as_written h
  obtain ⟨y, hy, e⟩ := stated_rewritten blind sql (createdQuery m)
  have hq : Says leftOut y q := by
    rcases e with e | e
    · rwa [e] at hs
    · rw [e] at hs; exact says_beside hs
  rcases createdQuery_asks m with ha | ⟨e, ho⟩
  · exact ⟨_, y, ha, hy, hq, hw⟩
  · refine absurd (hy.has (by decide +kernel) ?_) (says_query hq)
    rw [e]
    obtain ⟨o, hmem, -⟩ := List.any_eq_true.1 ho
    obtain ⟨m', hm', hh⟩ := has_of_folded hmem
    cases List.mem_singleton.1 hm'
    have : Along (createdPath ++ ["parent"]) (undecorated m) := has_mapAt (qs := []) (by simpa using Along.start (qs := ["option_list"]) (by simpa using hh))
    exact Along.start (qs := createdPath.drop 2 ++ ["parent"]) this

end Flowtract.GoogleSql.Tree
