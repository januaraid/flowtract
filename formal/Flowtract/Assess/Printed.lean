import Flowtract.Assess.Render

/-!
# Flowtract.Assess.Printed — what a diagnosis contains is in every form it is printed in

The counts, the classes of a table, the premises of the reading, and that nothing was verified: said of the text, of the JSON form and of
the summaries, not only of the values they are made from.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (Json)
open Flowtract.Translate (strs)

private theorem piece {α β : Type} (f : α → List β) {l : List α} {a : α} (h : a ∈ l) : f a <:+: l.flatMap f := by
  obtain ⟨x, y, rfl⟩ := List.append_of_mem h
  exact ⟨x.flatMap f, y.flatMap f, by simp⟩

private theorem text_begins (xs : List String) (x : String) : ∃ rest, String.join (((x :: xs).map (· ++ "\n"))) = x ++ rest := by
  refine ⟨"\n" ++ String.join (xs.map (· ++ "\n")), ?_⟩
  simp [String.append_assoc]

/-- 題名: 診断は、どの形で出しても、何も検証していないと述べる

文字の出力は、その文で始まる。JSON と集計は、その文と、検証の状態が「なし」であることを項目に持つ。

変数:
* `b` — 診断の始まりで決まったもの
* `r` — 渡された結果
* `form` — 集計の形 -/
theorem unverified_said {sha : ByteArray → String} (b : Base sha) (r : Result) (form : Cli.SummaryForm) :
    (∃ rest, text b r = deliveredMessage ++ rest) ∧
    (∃ fields, json b r = .obj fields ∧ ("message", .str deliveredMessage) ∈ fields ∧ ("verification", .str Adapter.verificationState) ∈ fields) ∧
    (∃ fields, ((summarise b r).doc form).toJson = .obj fields ∧ (Label.text .message, .str (Label.text .messageText)) ∈ fields ∧
      (Label.text .verification, .str (Label.text .none_)) ∈ fields) ∧
    (Label.text .message ++ ": " ++ Label.text .messageText) ∈ ((summarise b r).doc form).lines "" ∧
    (Label.text .verification ++ ": " ++ Label.text .none_) ∈ ((summarise b r).doc form).lines "" := by
  refine ⟨text_begins _ _, ⟨_, rfl, by simp, by simp⟩, ?_, ?_, ?_⟩
  · cases form <;> exact ⟨_, rfl, .tail _ (.head _), .tail _ (.tail _ (.tail _ (.head _)))⟩
  all_goals cases form <;>
    simp [Summary.doc, Doc.lines, Doc.fieldLines, Atom.text]

/-- 題名: 渡された診断の対象は、どれも、区分のすべてが、JSON の出力のその対象の項目と、文字の出力のその対象についての行に書かれる

変数:
* `b` — 診断の始まりで決まったもの
* `r` — 渡された結果
* `t` — 結果の中の対象
* `h` — 最終のテーブルか、指定した対象であること。ほかのテーブルの区分は、文字の出力では、ノードの一覧に書く -/
theorem classes_shown {sha : ByteArray → String} (b : Base sha) (r : Result) (t : TargetReport) (ht : t ∈ r.targets) :
    (∃ fields table, json b r = .obj fields ∧ ("tables", .arr (r.targets.map targetJson)) ∈ fields ∧
      targetJson t = .obj table ∧ ("name", .str t.name) ∈ table ∧ ("classes", strs (t.classes.map Class.word)) ∈ table) ∧
    ((b.target.isSome || t.final) = true → finalLines t <:+: textLines b r ∧
      ∃ more, ("  " ++ oneLine t.name ++ " — " ++ " + ".intercalate (t.classes.map Class.name) ++ more) ∈ finalLines t) := by
  refine ⟨⟨_, _, rfl, by simp, rfl, by simp, by simp [classesJson]⟩, fun hs => ⟨?_, ?_⟩⟩
  · have hin : t ∈ summarised b r := by
      unfold summarised
      split
      · exact ht
      · rename_i hb
        exact List.mem_filter.2 ⟨ht, by simpa [hb] using hs⟩
    refine (piece finalLines hin).trans ⟨headLines b r, middleLines b r ++ r.nodes.flatMap (nodeLines b r) ++ tailLines b r, ?_⟩
    simp only [textLines, List.append_assoc]
  · refine ⟨(if t.marks.isEmpty then "" else ", not unconditional: see " ++ "below") ++ (if t.classes.contains .inRange then "" else
      " [" ++ countText ((t.below.map (·.1)).eraseDups.length) "node(s) with obstacles, of " ++ toString (t.closure.filter (!Adapter.isSentName ·)).length ++ " in its closure]"),
      List.mem_cons.2 (.inl ?_)⟩
    simp only [headline, classesText, String.append_assoc]

/-- 題名: 成果物の読み取りについて外で確かめる前提は、どれも、JSON の出力に全文で、文字の出力に最初の一文で書かれる

変数:
* `b` — 診断の始まりで決まったもの
* `r` — 渡された結果
* `p` — 前提の文 -/
theorem premise_printed {sha : ByteArray → String} (b : Base sha) (r : Result) (p : String) (h : p ∈ premisesOf b r) :
    ("  " ++ oneLine (firstSentence p)) ∈ textLines b r ∧
      ∃ fields, json b r = .obj fields ∧ ("outsidePremises", strs (premisesOf b r)) ∈ fields := by
  refine ⟨List.mem_append_right _ ?_, _, rfl, by simp⟩
  have h1 : ("  " ++ oneLine (firstSentence p)) ∈ premiseLines (premisesOf b r) :=
    List.mem_append_right _ (List.mem_map.2 ⟨p, h, rfl⟩)
  unfold tailLines
  simp only [List.mem_append]
  simp [h1]

private theorem mem_fieldsJson {l : Label} {d : Doc} : ∀ {fs : List (Label × Doc)}, (l, d) ∈ fs → (l.text, d.toJson) ∈ Doc.fieldsJson fs
  | (_, _) :: fs, h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_fieldsJson h)

/-- 題名: 最終テーブルの位置づけごとの件数は、JSON の出力と件数つきの集計に、0 のものも含めてすべて入り、0 でない件数は、文字の出力に 1 行ずつ書かれる

変数:
* `b` — 診断の始まりで決まったもの
* `r` — 渡された結果
* `s` — 位置づけ。例: 「契約があれば範囲内」
* `counts` — 最終テーブルの件数の項目
* `all` — すべてのテーブルの件数 -/
theorem counts_shown {sha : ByteArray → String} (b : Base sha) (r : Result) (s : Standing) (hs : s ∈ Standing.all) :
    (standingCount (summarised b r) s ≠ 0 →
      ∃ more, ("  " ++ toString (standingCount (summarised b r) s) ++ "  " ++ s.text ++ more) ∈ textLines b r) ∧
    (∃ fields counts all, json b r = .obj fields ∧ ("overview", .obj [("finalTables", .obj counts), ("allTables", all)]) ∈ fields ∧
      ((Label.standing s).text, .num (toString (standingCount (summarised b r) s))) ∈ counts) ∧
    ∃ fields counts all, (summarise b r).doc .counts = .obj fields ∧ (.overview, .obj [(.finalTables, .obj counts), (.allTables, all)]) ∈ fields ∧
      (.standing s, .count (standingCount (summarised b r) s)) ∈ counts := by
  have hc : (Label.standing s, Doc.count (standingCount (summarised b r) s)) ∈
      (Label.total, Doc.count (Counts.of (summarised b r)).total) :: (.restingOnContract, .count (Counts.of (summarised b r)).underContract) ::
        (Counts.of (summarised b r)).standings.map fun x => (Label.standing x.1, Doc.count x.2) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(s, _), List.mem_map.2 ⟨s, hs, rfl⟩, rfl⟩))
  refine ⟨fun h => ?_, ⟨_, _, overviewJson r.targets, rfl, ?_, mem_fieldsJson hc⟩, ⟨_, _, (Counts.of r.targets).doc, rfl, ?_, hc⟩⟩
  rotate_left
  · show ("overview", Json.obj [("finalTables", overviewJson (summarised b r)), ("allTables", overviewJson r.targets)]) ∈ _
    simp
  · refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
    exact List.mem_cons_self
  have key : ∃ more, ("  " ++ toString (standingCount (summarised b r) s) ++ "  " ++ s.text ++ more) ∈ overviewLines b r := by
    refine ⟨if s == .within then restingText (summarised b r) else "", List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨s, hs, ?_⟩)))⟩
    split
    · exact absurd ‹_› h
    · rfl
  obtain ⟨more, hm⟩ := key
  refine ⟨more, ?_⟩
  have hh : ("  " ++ toString (standingCount (summarised b r) s) ++ "  " ++ s.text ++ more) ∈ headLines b r := by
    unfold headLines
    simp only [List.mem_append, hm, true_or, or_true]
  simp only [textLines, List.mem_append, hh, true_or]

/-- 題名: 受け付けない相手の分かっている妨げは、文字の出力の行にも JSON の項目にも、その相手と根拠が書かれる

その行と項目が出力に入ることは、`obstacle_shown` が述べる。

変数:
* `kind` — ノードの種別
* `o` — 妨げ
* `x` — 受け付けない相手と、その根拠 -/
theorem refusal_shown (kind : String) (o : Obstacle) (x : Refusal) (h : refusal? kind o = some x) :
    (∃ before after, obstacleLine kind o = before ++ (" — not accepted by " ++ x.by_.word ++ " itself: " ++ x.ground) ++ after) ∧
    ∃ fields, obstacleJson kind o = .obj fields ∧ ("refusedBy", .str x.by_.word) ∈ fields ∧ ("ground", .str x.ground) ∈ fields := by
  refine ⟨⟨"      " ++ (featureText o.feature ++ " — " ++ o.cls.name ++ " [" ++ o.basis.word ++
    (match o.part with | some .create | none => "" | some p => ", " ++ p.word ++ " query") ++ "]: " ++ oneLine o.detail), " — " ++ causeText kind o, ?_⟩, _, rfl, ?_, ?_⟩
  · simp only [obstacleLine, h, String.append_assoc]
    generalize o.part = q
    cases q with
    | none => rfl
    | some p => cases p <;> rfl
  all_goals simp [h]

/-- 題名: 診断が、作成のクエリの解析の答えから「出力の列」の妨げとしたものと、GoogleSQL の文法に無い集合演算の妨げには、BigQuery が受け付けないことが示される

作れない列が、必ず「出力の列」の妨げになることは、この命題は述べない。

変数:
* `kind` — ノードの種別
* `o` — 解析の答えから分かった妨げ -/
theorem column_refused (kind : String) (o : Obstacle) (hb : o.basis = .analysis)
    (h : o.feature = .matter .outputColumn ∧ o.part = some .create ∨ ∃ p ∈ setOperations, p.1.toList <+: o.detail.toList) :
    ∃ x, refusal? kind o = some x ∧ x.by_ = .bigQuery := by
  unfold refusal?
  rw [hb]; dsimp only
  split
  · exact ⟨_, rfl, rfl⟩
  · rename_i hn
    rcases h with h | ⟨p, hp, he⟩
    · exact absurd h hn
    · cases hf : setOperations.find? (·.1.toList.isPrefixOf o.detail.toList) with
      | none => exact absurd (List.isPrefixOf_iff_prefix.2 he) (List.find?_eq_none.1 hf p hp)
      | some q => exact ⟨_, rfl, rfl⟩

/-- 題名: 解析されたクエリが読む外部の入力テーブルは、スキーマが分からなければ、「スキーマの分からないテーブル」の一覧に入る。読むテーブルの分からないクエリもあるノードについては、依存先に宣言された、モデルでないテーブルに限る

変数:
* `b` — 診断の始まりで決まったもの
* `r` — 渡された結果
* `n` — テスト以外のノードの診断
* `p` — その 1 つのクエリの診断
* `d` — テーブルの完全な名前
* `hl` — そのノードのどのクエリも、読むテーブルの名前が分かっているか、`d` が依存先に宣言されていて、SQL がモデルとして挙げるものでないこと -/
theorem read_without_schema {sha : ByteArray → String} (b : Base sha) (r : Result) (n : NodeReport) (hn : n ∈ r.nodes) (ht : n.sort ≠ .test)
    (p : PartReport) (hp : p ∈ n.parts) (d : String) (hd : d ∈ p.reads) (hl : listed n.parts = true ∨ (d ∈ n.deps ∧ d ∉ n.models)) (hx : d ∈ externalInputs b)
    (hs : b.project.schemas.contains d = false) : d ∈ withoutSchema b r := by
  have hm : n ∈ r.nodes.filter (·.sort != .test) := List.mem_filter.2 ⟨hn, by simpa using ht⟩
  have h1 : (Lookup.setOf ((r.nodes.filter (·.sort != .test)).flatMap (·.needsColumns))).contains d = true := by
    rw [Lookup.setOf_contains, List.contains_iff_mem]
    refine List.mem_flatMap.2 ⟨n, hm, List.mem_append_left _ (List.mem_append_left _ ?_)⟩
    unfold NodeReport.reads
    split
    · exact List.mem_flatMap.2 ⟨p, hp, hd⟩
    · rename_i h; exact List.mem_filter.2 ⟨(hl.resolve_left h).1, by simpa using (hl.resolve_left h).2⟩
  have h2 : (Lookup.setOf ((r.nodes.filter (·.sort != .test)).flatMap fun n => n.parts.flatMap (·.reads))).contains d = true := by
    rw [Lookup.setOf_contains, List.contains_iff_mem]
    exact List.mem_flatMap.2 ⟨n, hm, List.mem_flatMap.2 ⟨p, hp, hd⟩⟩
  refine List.mem_filter.2 ⟨hx, ?_⟩
  rw [h1, h2, hs]
  simp

end Flowtract.Assess
