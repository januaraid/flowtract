import Flowtract.GoogleSql.Tree.MeantAll
import Flowtract.GoogleSql.Tree.Say.Reads

/-!
# Flowtract.GoogleSql.Tree.Say.Meant — a query that was read permits what the query means without the scans the reader wrote

`Meant` states the meaning of a query without the bodies the reader wrote; `Scan.Ev.of_meant` compares it with the meaning of a tree that satisfies `Scan.Apt`. A tree that was read satisfies it (`Scan.Written.apt`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Err Value)

theorem apt_snd {α : Type} {as : List (α × Expr)} (h : ∀ a ∈ as, a.2.Apt) : ∀ a ∈ as.map (·.2), a.Apt := fun _ hm => by
  obtain ⟨q, h1, rfl⟩ := List.mem_map.1 hm; exact h q h1

theorem lit_args {as : List Expr} (h : ∀ a ∈ as, a.Apt) (t : Ty) (l : Lit) (e : Bool) (i : Int) : ∀ a ∈ as ++ [.lit t l e i], a.Apt := fun a hm => by
  rcases List.mem_append.1 hm with hm | hm
  · exact h a hm
  · cases List.mem_singleton.1 hm; exact .lit

theorem castExpr_apt {c : CastData} {e : Expr} (h : castExpr c = .ok e) (ha : c.2.1.Apt) (hf : ∀ x, c.2.2.2.1 = some x → x.Apt) (hz : ∀ x, c.2.2.2.2.1 = some x → x.Apt) : e.Apt := by
  unfold castExpr at h
  split at h <;> cases h
  all_goals first
  | exact .cast ha
  | (refine .call fun a hm => ?_
     simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
     rcases hm with rfl | rfl | rfl <;> first | exact ha | exact hf _ rfl | exact hz _ rfl | exact .cast ha | exact .lit)
  | (refine .call fun a hm => ?_
     simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
     rcases hm with rfl | rfl <;> first | exact ha | exact hf _ rfl | exact .cast ha | exact .lit)

theorem jsonArgument_apt {a : Expr} (h : a.Apt) : (jsonArgument a).Apt := by
  unfold jsonArgument
  split
  · refine .call fun b hm => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact h
    · exact .call nofun
  · exact h

theorem drawnArgs_apt {f : Fn} {as : List Expr} (h : ∀ a ∈ as, a.Apt) : ∀ a ∈ drawnArgs f as, a.Apt := by
  intro a hm
  unfold drawnArgs at hm
  split at hm
  · rcases List.mem_append.1 hm with hm | hm
    · exact h a hm
    · cases List.mem_singleton.1 hm; exact .call nofun
  · split at hm
    · cases as with
      | nil => cases hm
      | cons b as =>
        rcases List.mem_cons.1 hm with rfl | hm
        · exact jsonArgument_apt (h _ List.mem_cons_self)
        · exact h a (List.mem_cons_of_mem _ hm)
    · exact h a hm

theorem join_apt {as : List Expr} {y : Option (String × Expr)} {o : List OrderItem} (h : ∀ a ∈ as, a.Apt) (hy : ∀ p, y = some p → p.2.Apt) : ∀ a ∈ Agg.join as y o, a.Apt := by
  intro a hm
  simp only [Agg.join, List.mem_append, List.mem_map, Option.mem_toList] at hm
  rcases hm with hm | ⟨p, hp, rfl⟩ | ⟨i, -, rfl⟩
  · exact h a hm
  · exact hy p hp
  · exact .col

theorem readAggregate_apt {h : Head} {i : Scan} {ks : List (Col × Expr)} {as : List (Col × Agg)} (hg : groupingReasons i.head ks as [] [] = []) (hs : (Scan.aggregate h i ks as).Apt) :
    (readAggregate h i ks as).Apt := by
  unfold readAggregate
  split
  · exact .keyedAggregate hs (reasons_apart hg) (by assumption) rfl
  · exact hs

theorem readSetOp_apt {h : Head} {k : String} {is : List (Scan × List Col)} (hg : setApart h k is = true) (hs : (Scan.setOp h k is).Apt) : (readSetOp h k is).Apt := by
  cases e : readSetOp h k is with
  | setOp => unfold readSetOp at e; split at e <;> try split at e
             all_goals first | cases e; exact hs | cases e
  | keyed h' s b =>
    have : h' = h ∧ s = .setOp h k is := by unfold readSetOp at e; split at e <;> try split at e
                                            all_goals first | cases e; exact ⟨rfl, rfl⟩ | cases e
    obtain ⟨rfl, rfl⟩ := this
    exact .keyedSet hs hg e
  | _ => unfold readSetOp at e; split at e <;> try split at e
         all_goals cases e

theorem readPivot_apt {h : Head} {i : Scan} {ks : List (Col × Expr)} {calls : List Agg} {t : Expr} {vs : List Expr} {cs : List (Col × Int × Int)} (hg : pivotApart i.head ks calls t vs cs = true)
    (hs : (Scan.pivot h i ks calls t vs cs).Apt) : (readPivot h i ks calls t vs cs).Apt := by
  have : readPivot h i ks calls t vs cs = .pivot h i ks calls t vs cs ∨ ∃ b, readPivot h i ks calls t vs cs = .keyed h (.pivot h i ks calls t vs cs) b := by
    unfold readPivot; split
    · split
      · exact .inr ⟨_, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  rcases this with e | ⟨b, e⟩
  · rw [e]; exact hs
  · rw [e]; exact .keyedPivot hs hg e

theorem readAnalytic_apt {h : Head} {i : Scan} {gs : List WinGroup} (hg : windowsApart h i.head gs = true) (hs : (Scan.analytic h i gs).Apt) : (readAnalytic h i gs).Apt := by
  have : readAnalytic h i gs = .analytic h i gs ∨ ∃ b, readAnalytic h i gs = .keyed h (.analytic h i gs) b := by
    unfold readAnalytic; split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  rcases this with e | ⟨b, e⟩
  · rw [e]; exact hs
  · rw [e]; exact .keyedWindows hs hg e

theorem readArray_apt {h : Head} {i : Option Scan} {as : List Expr} {es : List Col} {off : Option Col} {on : Option Expr} {out : Bool} (hs : (Scan.array h i as es off on out).Apt) :
    (readArray h i as es off on out).Apt := by
  unfold readArray
  split
  · split
    · exact .keyedArray hs (by assumption) rfl
    · exact hs
  · exact hs

mutual
theorem Expr.Written.apt : ∀ {a : Expr}, a.Written → a.Apt
  | _, .lit _ => .lit
  | _, .col => .col
  | _, .call _ h => .call (drawnArgs_apt fun a hm => (h a hm).apt)
  | _, .cast hc h1 h2 h3 => castExpr_apt hc h1.apt (fun x e => (h2 x e).apt) fun x e => (h3 x e).apt
  | _, .json h => .call (lit_args (as := [_]) (fun _ hm => List.mem_singleton.1 hm ▸ h.apt) _ _ _ _)
  | _, .makeStruct h => .makeStruct fun a hm => (h a hm).apt
  | _, .getField h => .getField h.apt
  | _, .withExpr h1 h2 => .withExpr (apt_snd fun v hm => (h1 v hm).apt) h2.apt rfl
  | _, .subquery h1 h2 => .subquery (fun x e => (h1 x e).apt) h2.apt
theorem Agg.Written.apt : ∀ {a : Agg}, a.Written → a.Apt
  | _, .mk _ _ h1 h2 _ => .mk (join_apt (fun a hm => (h1 a hm).apt) fun y e => (h2 y e).apt)
  | _, .extreme _ _ _ h1 h2 _ => .mk (join_apt (fun a hm => List.mem_singleton.1 hm ▸ h1.apt) fun y e => by cases e; exact h2.apt)
theorem Win.Written.apt : ∀ {a : Win}, a.Written → a.Apt
  | _, .mk h _ _ => .mk fun a hm => (h a hm).apt
theorem WinGroup.Written.apt : ∀ {g : WinGroup}, g.Written → ∀ q ∈ g.flat, q.2.2.2.Apt
  | _, .mk h, _, hm => by
    obtain ⟨f, h1, rfl⟩ := List.mem_map.1 hm
    exact (h f h1).apt
theorem TvfArg.Written.apt : ∀ {a : TvfArg}, a.Written → a.Apt
  | _, .scalar h => .scalar h.apt
  | _, .relation h => .relation h.apt
  | _, .model => .model
theorem Scan.Written.apt : ∀ {s : Scan}, s.Written → s.Apt
  | _, .singleRow _ => .singleRow
  | _, .table _ _ => .table
  | _, .version _ _ _ => .keyedVersion .table
  | _, .filter _ h1 h2 => .filter h1.apt h2.apt
  | _, .project _ h1 h2 => .project (apt_snd fun c hm => (h1 c hm).apt) h2.apt
  | _, .join _ h1 h2 h3 => .join h1.apt h2.apt fun x e => (h3 x e).apt
  | _, .aggregate _ hg h1 h2 h3 => readAggregate_apt hg (.aggregate h1.apt (apt_snd fun c hm => (h2 c hm).apt) fun a hm => (h3 a hm).apt)
  | _, .grouping _ hn hg h1 h2 h3 => .grouping h1.apt (apt_snd fun c hm => (h2 c hm).apt) (fun a hm => (h3 a hm).apt) hn hg rfl
  | _, .analytic _ hg h1 h2 => readAnalytic_apt hg (.analytic h1.apt fun q hm => by
      obtain ⟨g, h3, h4⟩ := List.mem_flatMap.1 hm
      exact (h2 g h3).apt q h4)
  | _, .setOp (h := h) (k := k) _ hg h1 => readSetOp_apt (hg :) (.setOp fun i hm => (h1 i hm).apt)
  | _, .array _ h1 h2 h3 => readArray_apt (.array (fun s e => (h1 s e).apt) (fun a hm => (h2 a hm).apt) fun x e => (h3 x e).apt)
  | _, .withs _ h1 h2 => .withs (fun e hm => (h1 e hm).apt) h2.apt
  | _, .withRef _ => .withRef
  | _, .recursive _ h1 h2 => .recursive (fun _ hm => List.mem_singleton.1 hm ▸ h1.apt) fun _ hm => List.mem_singleton.1 hm ▸ h2.apt
  | _, .recursiveRef _ => .recursiveRef
  | _, .tvf _ h => .tvf fun a hm => (h a hm).apt
  | _, .pivot _ hg h1 h2 h3 h4 h5 => readPivot_apt hg (.pivot h1.apt (apt_snd fun c hm => (h2 c hm).apt) (fun a hm => (h3 a hm).apt) h4.apt fun v hm => (h5 v hm).apt)
  | _, .unpivot _ h1 _ _ h2 => .unpivot h1.apt (apt_snd fun c hm => (h2 c hm).apt)
  | _, .sample _ h1 _ => .sample h1.apt
  | _, .orderBy _ h1 => .orderBy h1.apt
  | _, .limit _ h1 _ _ => .limit h1.apt
end

/-- 意味: 問い合わせ文に、読み取りが添えた本体を使わずに許す結果（`Meant.Scan.Ev`）。出力の列の順に値を並べた行の集まりか、エラー。 -/
inductive Meant.Stmt.Ev (M : Meaning) (tables : Tables) (s : Stmt) : Except Err (List (List Value)) → Prop
  | rows {l vs t} : Meant.Scan.Ev M (.mk tables []) .empty s.scan (.ok l) → l.mapM (Asn.vals · (s.output.map (·.2.id))) = some vs → t.Perm vs → Meant.Stmt.Ev M tables s (.ok t)
  | err {e} : Meant.Scan.Ev M (.mk tables []) .empty s.scan (.error e) → Meant.Stmt.Ev M tables s (.error e)

/-- 題名: 読み取った問い合わせは、書き直した走査の本体を使わずに述べた意味で許される結果を、中のどこに書き直した走査があっても、すべて許す

GROUP BY と DISTINCT と集合演算の値の等しさによるまとめ、PIVOT、窓関数の区画、GROUPING SETS・ROLLUP・CUBE、条件の付いた UNNEST、WITH 式が、互いの入力や副問い合わせや WITH の問い合わせの中に、いくつ重なっていてもよい。

述べていないこと:
* 逆の向き。書き直した本体は、ここに述べた意味より多くの結果を許しうる（許される結果が広い分には、検証の成立は正しい）
* テーブルの過去の版の意味。本体の結果をそのまま使う
* 計算し直しうる項目のある結合を書き直した文（前提 `hn`。そのような項目を読まない文では、`vol` が無い）。その書き直し 1 つについては `againJoin_all` が述べる
* WITH 式の中の副問い合わせが、WITH 式を囲む `IF` などが必要としない行で失敗しうること。本体はそれを許す

変数:
* `D` — パイプラインの宣言。書き直した走査の使う関数が、外部の処理として宣言されていないこと（`hB`）は、変換のどの場合にも成り立つ
* `w` — 実行の環境
* `node` — ノードの名前
* `vol` — 同じ引数に違う値を返しうる関数
* `tables` — テーブルの内容
* `s` — 読んだ問い合わせ
* `res` — 結果 -/
theorem Stmt.Ev.of_meant {D : Decls} {w : Core.World} {node : String} (hB : D.Bodies) {vol : Option (Fn → Bool)} {tables : Tables} {s : Stmt} (hs : s.Written vol) (hn : ∀ v, vol = some v → s.scan.original = s.scan)
    {res : Except Err (List (List Value))} (h : Meant.Stmt.Ev (meaning D w node) tables s res) : Stmt.Ev (meaning D w node) tables s res := by
  have ha : s.scan.Apt := by
    obtain ⟨-, t, ht, e⟩ := hs
    cases vol with
    | none => exact e ▸ ht.apt
    | some v => rw [← hn v rfl, e, Scan.finished, Scan.original_again]; exact ht.apt
  cases h with
  | rows h1 h2 h3 => exact .rows (Scan.Ev.of_meant hB h1 ha .nil) h2 h3
  | err h1 => exact .err (Scan.Ev.of_meant hB h1 ha .nil)

end Flowtract.GoogleSql.Tree
