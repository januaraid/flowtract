import Flowtract.GoogleSql.Tree.Answered
import Flowtract.GoogleSql.Tree.Outputs
import Flowtract.GoogleSql.Tree.DocTyped
import Flowtract.GoogleSql.Tree.Stages

/-!
# Flowtract.GoogleSql.Tree.AnsweredRows — what `Stmt.answered_ev` takes for granted holds for every converted materialized view

`Stmt.answered_ev` asks that the output columns of the query are columns of its rows, and that these have values of the types of the columns. `Stmt.answered_rows` shows both where the query that was written was converted, its plan meets no error where it is read, and the types of its columns are those the conversion accepts for a materialized view (`answerable`). `Stmt.answered_permits` is `Stmt.answered_ev` without the two.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Row Err Value Each Rel SqlType)

variable {D : Decls} {w : World} {S : Core.Source} {node : String} {T : Tables}

/-- A plan with the hoisted operators meets no error only if the plan below them meets none. -/
theorem docClean_hoist : ∀ (hs : List Hoist) (n : Nat) (q : Rel) {o : Row}, (hoist hs n q).DocClean w S node o → q.DocClean w S node o
  | [], _, _, _, h => h
  | h :: hs, n, q, _, H => by
    have := docClean_hoist hs (n + 1) (h.over n q) H
    cases h with
    | sub | call | value | fresh => exact this.1

/-- **The rows of a converted scan have values of the types of its columns.**

題名: 変換した走査の、計画がエラーに出会わないときの行には、どの列にも、列の型の値がある -/
theorem Scan.typed (hT : TablesOk D T S) (hw : w.Conforms D.core.contracts) (hS : S.Given D.core) {s : Scan} {P : Plan} (h : s.conv D [] {} = .ok P) {ρo : Row} (ha : P.rel.DocClean w S node ρo) {l : List Asn}
    (hv : Scan.Ev (meaning D w node) (.mk T []) .empty s (.ok l)) : ∀ r ∈ l, ∀ c ∈ P.cols, ∃ t v, c.type.sql? = some t ∧ r c.id = some v ∧ v.HasType t := fun r hr c hc => by
  obtain ⟨_, t, h1, h2, h3, -⟩ := Scan.sim (D := D) (w := w) (db := S) (node := node) (W := []) (x := .mk T []) ⟨hT, trivial⟩ s h _ ρo _ (Sees.empty _ _) ha hv
  cases h1
  obtain ⟨ρ, hρ, h4⟩ := Each.to_mem h3 r hr
  obtain ⟨ts, h5, h6⟩ := conv_exact s h
  have h7 := P.rel.doc_typed hw hS h5 (.inr rfl) h2 ρ hρ
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
  obtain ⟨u, h8, h9⟩ := Each.get h6 hi
  obtain ⟨v, h10, h11⟩ := Core.Row.Typed.get h7 h8
  exact ⟨u, v, sqlType_ok h9, (h4.2 i c (by simp [slots, hi])).trans h10, h11⟩

theorem slot_mem {cs : List Col} {c : Col} {k : Nat} {i : Nat} (h : place (slots cs ++ List.replicate k none) c = .ok i) : c ∈ cs := by
  have := List.mem_of_getElem? (place_ok h)
  simpa [slots, List.mem_replicate] using this

theorem answerOut_mem {c : String × Col} (hs : storedCol c.2 = none) : ∀ {l : List (String × Col)} {b : Nat}, c ∈ l → c ∈ answerOut b l
  | d :: l, b, h => by
    unfold answerOut
    rcases List.mem_cons.1 h with rfl | h
    · simp [eitherCol, hs]
    · split <;> exact List.mem_cons_of_mem _ (answerOut_mem hs h)

theorem answerCols_mem {c : String × Col} {e : Expr} (hs : eitherCol c.2 = some e) : ∀ {l : List (String × Col)} {b : Nat}, c ∈ l → ∃ k, (k, e) ∈ answerCols b l
  | d :: l, b, h => by
    unfold answerCols
    rcases List.mem_cons.1 h with rfl | h
    · rw [hs]; exact ⟨_, List.mem_cons_self ..⟩
    · split
      · exact answerCols_mem hs h
      · obtain ⟨k, hk⟩ := answerCols_mem hs h (b := b + 1); exact ⟨k, List.mem_cons_of_mem _ hk⟩

theorem answerCols_stored : ∀ {l : List (String × Col)} {b : Nat} {a : Col × Expr}, a ∈ answerCols b l → storedCol a.1 ≠ none
  | d :: l, b, a, h => by
    unfold answerCols at h
    split at h
    · exact answerCols_stored h
    · rename_i e he
      rcases List.mem_cons.1 h with rfl | h
      · intro hn
        have e1 : (storedCol d.2).isSome = true := by unfold eitherCol at he; cases hd : storedCol d.2 <;> simp_all
        unfold storedCol at hn e1
        dsimp only at hn
        split at hn <;> simp_all
      · exact answerCols_stored h

private theorem fill {cs : Slots} {k : Nat} (hs : List Hoist) : (cs ++ List.replicate k none) ++ hs.map (fun _ => (none : Option Col)) = cs ++ List.replicate (k + hs.length) none := by
  rw [List.append_assoc, List.map_const', List.replicate_append_replicate]

/-- A column among the arguments of a converted call is a column of the row. -/
theorem args_mem {cs : List Col} {c : Col} : ∀ {as : List Expr} {k : Nat} {r}, Exprs.conv D [] {} (slots cs ++ List.replicate k none) as = .ok r → .col c false ∈ as → c ∈ cs
  | a :: as, k, r, h, hm => by
    simp only [Exprs.conv] at h
    split at h
    · rename_i hp
      rcases List.mem_cons.1 hm with rfl | hm
      · simp [partOf] at hp
      · exact args_mem h hm
    · simp only [bind_ok] at h
      obtain ⟨⟨e, hs⟩, h1, ⟨es, hs'⟩, h2, -⟩ := h
      rcases List.mem_cons.1 hm with rfl | hm
      · simp only [Expr.conv, bind_ok, colExpr] at h1
        obtain ⟨i, h1, -⟩ := h1
        simp only [Bool.false_eq_true, ite_false, bind_ok] at h1
        obtain ⟨i, h1, -⟩ := h1
        exact slot_mem h1
      · rw [fill] at h2; exact args_mem h2 hm

/-- The same of the computed columns of a scan. -/
theorem computed_mem {cs : List Col} {c d : Col} {f : Fn} {t : Ty} {bs : List Expr} (hb : .col c false ∈ bs) : ∀ {as : List (Col × Expr)} {k : Nat} {r}, Computed.conv D [] {} (slots cs ++ List.replicate k none) as = .ok r → (d, .call f t bs) ∈ as → c ∈ cs
  | (_, a) :: as, k, r, h, hm => by
    simp only [Computed.conv, bind_ok] at h
    obtain ⟨⟨e, hs⟩, h1, ⟨es, hs'⟩, h2, -⟩ := h
    rcases List.mem_cons.1 hm with e1 | hm
    · cases e1
      simp only [Expr.conv, bind_ok] at h1
      obtain ⟨_, h1, -⟩ := h1
      exact args_mem h1 hb
    · rw [fill] at h2; exact computed_mem hb h2 hm

theorem computed_plain {E : List Extern} {c : Col} {a : Expr} : ∀ {as : List (Col × Expr)}, (c, a) ∈ as → (c, a.plain E) ∈ Computed.plain E as
  | (_, _) :: as, h => by
    rcases List.mem_cons.1 h with e | h
    · cases e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (computed_plain h)

/-- **What `Stmt.answered_ev` takes for granted.**

題名: マテリアライズドビューの問い合わせを書き替えた文が変換でき、その計画がエラーに出会わないなら、もとの問い合わせの出力の列は、どれも結果の行の列で、列の型の値を持つ

変数:
* `D`、`w`、`S`、`node` — 解析木の宣言、世界、計画の読む表（テーブルと、前にあるビュー）、読む文の名前
* `T` — 文が読むテーブル
* `s` — マテリアライズドビューの問い合わせ文
* `cols`、`q` — 書き替えた文を変換した、出力の列と計画
* `ρo` — ビューを読む所の、外側の行 -/
theorem Stmt.answered_rows (hT : TablesOk D T S) (hw : w.Conforms D.core.contracts) (hS : S.Given D.core) {s : Stmt} {cols : List (String × SqlType)} {q : Rel} (h : s.answered.conv D = .ok (cols, q))
    (ha : ∀ c ∈ s.output, ∀ t, c.2.type.sql? = some t → answerable t = true) {ρo : Row} (hq : q.DocClean w S node ρo) :
    (∀ c ∈ s.output, c.2.id ∈ s.scan.head.ids) ∧ ∀ l, Scan.Ev (meaning D w node) (.mk T []) .empty s.scan (.ok l) → ∀ r ∈ l, Answers s.output r := by
  have same := Scan.plain_same (D := D) (w := w) (node := node) s.scan (x := .mk T []) (x' := .mk T []) ⟨rfl, fun _ => trivial⟩
  suffices key : ∃ P : Plan, (s.scan.plain D.externs).conv D [] {} = .ok P ∧ P.rel.DocClean w S node ρo ∧ ∀ c ∈ s.output, c.2 ∈ P.cols by
    obtain ⟨P, h1, h2, h3⟩ := key
    refine ⟨fun c hc => ?_, fun l hl r hr c hc => ?_⟩
    · rw [same.head, Head.ids, ← conv_cols h1]; exact List.mem_map_of_mem (h3 c hc)
    · obtain ⟨t, v, h4, h5, h6⟩ := Scan.typed hT hw hS h1 h2 ((same.ev .empty _).1 hl) r hr c.2 (h3 c hc)
      exact ⟨t, v, h4, ha c hc t h4, h5, h6⟩
  replace h := Stmt.conv_ok h
  simp only [Stmt.convPlain, bind_ok] at h
  obtain ⟨P, h1, ts, -, ps, h3, h⟩ := h
  generalize hr : (if ps = List.range P.cols.length then P.rel else Rel.project (ps.map .col) P.rel) = q' at h
  split at h
  rotate_left; · simp at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have hP : P.rel.DocClean w S node ρo := by
    rw [← hr] at hq
    split at hq
    · exact hq
    · exact hq.1
  have placed : ∀ c ∈ s.answered.output, c.2 ∈ P.cols := fun c hc => by
    obtain ⟨i, -, h4⟩ := Each.to_mem (mapM_ok h3) c hc
    exact slot_mem (k := 0) (by simpa using h4)
  cases hs : s.steady with
  | true => rw [Stmt.answered_same hs] at h1 placed; exact ⟨P, h1, hP, placed⟩
  | false =>
    have some_of : ∃ a as, Computed.plain D.externs (answerCols (above (s.scan.head.all.map (·.id))) s.output) = a :: as := by
      obtain ⟨c, hc, h4⟩ : ∃ c ∈ s.output, (storedCol c.2).isNone = false := List.all_eq_false.1 hs |>.imp fun _ h => ⟨h.1, Bool.eq_false_iff.2 h.2⟩
      obtain ⟨e, he⟩ : ∃ e, eitherCol c.2 = some e := by cases h5 : storedCol c.2 <;> simp_all [eitherCol]
      obtain ⟨d, hd⟩ := answerCols_mem he hc (b := above (s.scan.head.all.map (·.id)))
      have := computed_plain (E := D.externs) hd
      cases h6 : Computed.plain D.externs (answerCols (above (s.scan.head.all.map (·.id))) s.output) with
      | nil => rw [h6] at this; cases this
      | cons a as => exact ⟨a, as, rfl⟩
    obtain ⟨a, as, h5⟩ := some_of
    simp only [Stmt.plain, Stmt.answered, hs, Bool.false_eq_true, ite_false, Scan.plain, h5, Scan.conv, bind_ok, refuse_else, bad_else] at h1
    obtain ⟨P', h1, ⟨es, hh⟩, h2, _, _, out, _, h7⟩ := h1
    have e1 := (checked_ok h7).symm
    refine ⟨P', h1, ?_, fun c hc => ?_⟩
    · rw [e1] at hP; exact docClean_hoist hh _ _ hP.1
    · cases h4 : eitherCol c.2 with
      | some e =>
        obtain ⟨d, hd⟩ := answerCols_mem h4 hc (b := above (s.scan.head.all.map (·.id)))
        have hd := computed_plain (E := D.externs) hd
        obtain ⟨e', -, rfl⟩ := Option.map_eq_some_iff.1 h4
        rw [h5] at hd
        exact computed_mem (k := 0) (d := d) (f := builtin "if") (t := c.2.type) (bs := Exprs.plain D.externs [coin, e', .col c.2 false]) (by simp [Exprs.plain, Expr.plain]) (by simpa using h2) hd
      | none =>
        have hn : storedCol c.2 = none := by cases h6 : storedCol c.2 <;> simp_all [eitherCol]
        have h6 := placed c (by simp only [Stmt.answered, hs, Bool.false_eq_true, ite_false]; exact answerOut_mem hn hc)
        rw [e1, Head.cols, kept, List.mem_filter] at h6
        rcases List.mem_append.1 h6.1 with h8 | h8
        · rw [conv_cols h1, ← same.head, Head.cols, kept]; exact List.mem_filter.2 ⟨h8, h6.2⟩
        · obtain ⟨a, ha, e⟩ := List.mem_map.1 h8
          exact absurd (e ▸ hn) (answerCols_stored ha)

/-- **The rows a materialized view gives, for a query that was converted**: `Stmt.answered_ev` with nothing left to assume of the query.

題名: 書き替えた問い合わせが変換でき、その計画がエラーに出会わないなら、許される結果は、もとの問い合わせに許される結果の行の、保存で変わりうる値のそれぞれを、そのままにするか、保存した後の値に替えたもののすべてである

変数:
* `D`、`w`、`S`、`node` — 解析木の宣言、世界、計画の読む表（テーブルと、前にあるビュー）、読む文の名前
* `T` — 文が読むテーブル
* `s` — マテリアライズドビューの問い合わせ文
* `cols`、`q` — 書き替えた文を変換した、出力の列と計画
* `ρo` — ビューを読む所の、外側の行
* `res` — 結果 -/
theorem Stmt.answered_permits (hE : ∀ n ∈ answerNames, Extern.leaves D.externs (builtin n) = true) (hT : TablesOk D T S) (hw : w.Conforms D.core.contracts) (hS : S.Given D.core) {s : Stmt} {cols : List (String × SqlType)} {q : Rel}
    (h : s.answered.conv D = .ok (cols, q)) (ha : ∀ c ∈ s.output, ∀ t, c.2.type.sql? = some t → answerable t = true) {ρo : Row} (hq : q.DocClean w S node ρo) (res : Except Err (List (List Value))) :
    Stmt.Ev (meaning D w node) T s.answered res ↔ match res with
      | .ok t => ∃ t₀, Stmt.Ev (meaning D w node) T s (.ok t₀) ∧ Each (EitherRow s.output) t₀ t
      | .error e => Stmt.Ev (meaning D w node) T s (.error e) :=
  let h := Stmt.answered_rows hT hw hS h ha hq
  Stmt.answered_ev hE h.1 h.2 res

/-- The columns to which the difference was added have the types of the original ones. -/
theorem answerOut_types : ∀ {cs : List (String × Col)} {b : Nat}, ∀ c ∈ cs, ∃ c' ∈ answerOut b cs, c'.2.type = c.2.type
  | c :: cs, b, x, hx => by
    unfold answerOut
    split
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, .head _, rfl⟩
      · let ⟨c', h1, h2⟩ := answerOut_types (b := b) x hx; exact ⟨c', .tail _ h1, h2⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, .head _, rfl⟩
      · let ⟨c', h1, h2⟩ := answerOut_types (b := b + 1) x hx; exact ⟨c', .tail _ h1, h2⟩

/-- Where every column of the converted query can be written both ways, so can every column of the query as the SQL has it. -/
theorem Stmt.answered_types {s : Stmt} {cols : List (String × SqlType)} {q : Rel} (h : s.answered.conv D = .ok (cols, q)) (ha : (cols.map (·.2)).all answerable = true) :
    ∀ c ∈ s.output, ∀ t, c.2.type.sql? = some t → answerable t = true := by
  intro c hc t ht
  obtain ⟨c', h1, h2⟩ : ∃ c' ∈ s.answered.output, c'.2.type = c.2.type := by
    unfold Stmt.answered; split
    · exact ⟨c, hc, rfl⟩
    · exact answerOut_types c hc
  obtain ⟨u, h3, h4⟩ := Each.to_mem (mapM_ok (Stmt.conv_columns h).2) c' h1
  have := sqlType_ok h4
  rw [h2, ht] at this; cases this
  exact List.all_eq_true.1 ha t h3

end Flowtract.GoogleSql.Tree
