import Flowtract.Translate.Followed

/-!
# Flowtract.Translate.Called — every call of a function of a script that the delivered translation replaced

`GoogleSql.Tree.item_called` is about one statement that is read. Here it is said of every statement of every script of a delivered translation (`step_calls_mean`), and the two hypotheses that one direction
of `GoogleSql.Tree.CallSite.Means` has about the meaning of the functions are proved for the meanings the proof goals are made with (`casts_plain`; `origin_holds`, for a text that is known to be a time zone, and so for every name accepted in `SET @@time_zone`, `named_origin_holds`).
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (hasMeaning scalarCallee Meaning)

/-- 意味: 引数の結果の並びに対する規則を持たない演算であること。 -/
private def plain : GoogleSql.Tree.Op → Bool
  | .between | .inList | .dateSub => false
  | _ => true

private def castNames : List String := ["GoogleSQL:date", "GoogleSQL:datetime", "GoogleSQL:time", "GoogleSQL:string", "GoogleSQL:timestamp", GoogleSql.Tree.zonedText]

private theorem plain_ops : (GoogleSql.Tree.ops.all fun x => !castNames.contains x.1.1 || plain x.2) = true := by decide +kernel

private theorem lookup_in {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} : ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | x :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_in h)

/-- 題名: 型の変換の代わりになる関数は、変換が使う意味では、引数の値だけで結果が決まる

`GoogleSql.Tree.CallSite.Means` の逆の向きの前提（`PlainCasts`）は、変換が使う意味で、いつも成り立つ。

変数:
* `D` — 解析木の宣言
* `cs` — プロジェクトの契約の並び
* `w` — 外部の関数の答え
* `node` — ノードの名前 -/
theorem casts_plain {D : GoogleSql.Tree.Decls} {cs : List ContractDecl} (h : D.externs = externs cs) (w : GoogleSql.Core.World) (node : String) :
    (GoogleSql.Tree.meaning D w node).PlainCasts := by
  intro f hf
  have hm : ∀ n ∈ ["GoogleSQL:date", "GoogleSQL:datetime", "GoogleSQL:time", "GoogleSQL:string", "GoogleSQL:timestamp", GoogleSql.Tree.zonedText], hasMeaning n = true := by decide +kernel
  have hc : scalarCallee D f = none := by
    have := known_no_contract [] cs (hm _ hf)
    unfold scalarCallee
    rw [show D.extern? f.name f.sig = none by unfold GoogleSql.Tree.Decls.extern? at this ⊢; rw [h]; exact this]
    rfl
  refine ⟨?_, fun h => by have := h.2; rw [hc] at this; cases this⟩
  rintro ps rs res ⟨-, -, -, op, ho, he⟩
  obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 ho
  have hp := List.all_eq_true.1 plain_ops _ (lookup_in h1)
  have hn : castNames.contains f.name = true := List.contains_iff_mem.2 hf
  simp only [hn, Bool.not_true, Bool.false_or] at hp
  unfold GoogleSql.Tree.Op.withSafe at h2
  split at h2 <;> cases h2
  · cases op <;> first | exact absurd hp (by decide) | (simp only [GoogleSql.Tree.Op.Early] at he)
  all_goals simp only [GoogleSql.Tree.Op.Early] at he

private theorem origin_op : GoogleSql.Tree.calledOp GoogleSql.Tree.zonedText [] false (some .timestamp) 2 = some (.fn (.builtin (.time .timestampIn))) := by decide +kernel

private theorem origin_sure : (match GoogleSql.Core.readDatetime GoogleSql.Tree.originText.toList with
    | .value (.datetime l) => GoogleSql.Core.inner l
    | _ => false) = true := by decide +kernel

/-- 題名: タイムゾーンだと分かる文字列では、起点を省いた TIMESTAMP_BUCKET の起点の計算は、変換が使う意味で、失敗しない

`GoogleSql.Tree.CallSite.Means` の逆の向きの、もう 1 つの前提（`OriginHolds`）は、そのような文字列で、いつも成り立つ。

変数:
* `D` — 解析木の宣言
* `cs` — プロジェクトの契約の並び
* `w` — 外部の関数の答え
* `node` — ノードの名前
* `z` — タイムゾーン -/
theorem origin_holds {D : GoogleSql.Tree.Decls} {cs : List ContractDecl} (h : D.externs = externs cs) (w : GoogleSql.Core.World) (node : String) {z : String} (hz : GoogleSql.Core.isZone z = true) :
    (GoogleSql.Tree.meaning D w node).OriginHolds (some (.str z)) := by
  intro e he
  have hc : scalarCallee D (GoogleSql.Tree.zoneCast GoogleSql.Tree.zonedText GoogleSql.Tree.textTy (.simple "TIMESTAMP") false) = none := by
    have := known_no_contract [] cs (show hasMeaning (GoogleSql.Tree.zoneCast GoogleSql.Tree.zonedText GoogleSql.Tree.textTy (.simple "TIMESTAMP") false).name = true by decide +kernel)
    unfold scalarCallee
    rw [show D.extern? _ _ = none by unfold GoogleSql.Tree.Decls.extern? at this ⊢; rw [h]; exact this]
    rfl
  simp only [GoogleSql.Tree.Meaning.Origin, GoogleSql.Tree.meaning, hc] at he
  rw [show GoogleSql.Tree.freshOf (GoogleSql.Tree.zoneCast GoogleSql.Tree.zonedText GoogleSql.Tree.textTy (.simple "TIMESTAMP") false).name = none by decide +kernel] at he
  obtain ⟨op, h1, h2⟩ := he
  have h3 : GoogleSql.Tree.calledFor (GoogleSql.Tree.zoneCast GoogleSql.Tree.zonedText GoogleSql.Tree.textTy (.simple "TIMESTAMP") false) [] (GoogleSql.Tree.Ty.simple "TIMESTAMP").sql? 2 =
      some (.fn (.builtin (.time .timestampIn))) := origin_op
  rw [show [some (GoogleSql.Core.Datum.str GoogleSql.Tree.originText), some (GoogleSql.Core.Datum.str z)].length = 2 from rfl, h3] at h1
  cases h1
  have hf : (GoogleSql.Core.BuiltinFn.time .timestampIn).entry.fails [some (.str GoogleSql.Tree.originText), some (.str z)] = false := by
    show ((!(GoogleSql.Core.isZone z && _)) && _) = false
    rw [hz]
    have hs := origin_sure
    split at hs
    · rename_i l hl; simp only [hl, hs, Bool.and_self, Bool.not_true, Bool.false_and]
    · cases hs
  obtain ⟨v, hv⟩ := w.env.fns.value_succeeds (f := .time .timestampIn) (ts := [.string, .string]) (u := .timestamp) (vs := [some (.str GoogleSql.Tree.originText), some (.str z)])
    (by decide +kernel) ⟨trivial, trivial, trivial⟩ (.inr hf)
  have h4 : GoogleSql.Tree.Op.value w.env (.fn (.builtin (.time .timestampIn))) [some (.str GoogleSql.Tree.originText), some (.str z)] = .ok v := hv
  rw [h4] at h2; cases h2

/-- `ItemKind.zone (some z)` is made by `zoneItem` alone, and from it comes every zone a replaced call knows by name (`GoogleSql.Tree.ZoneSet.named`).

題名: SET @@time_zone の定数を、名前の分かるタイムゾーンとして受け入れたなら、そのタイムゾーンでは、起点を省いた TIMESTAMP_BUCKET の起点の計算は、変換が使う意味で、失敗しない

変数:
* `D` — 解析木の宣言
* `cs` — プロジェクトの契約の並び
* `w` — 外部の関数の答え
* `node` — ノードの名前
* `e` — SET の右側に書かれた式
* `z` — タイムゾーン -/
theorem named_origin_holds {D : GoogleSql.Tree.Decls} {cs : List ContractDecl} (h : D.externs = externs cs) (w : GoogleSql.Core.World) (node : String) {e z : String}
    (hz : (GoogleSql.Tree.zoneItem e).1 = .zone (some z)) : (GoogleSql.Tree.meaning D w node).OriginHolds (some (.str z)) := by
  refine origin_holds h w node ?_
  unfold GoogleSql.Tree.zoneItem at hz
  split at hz
  · rename_i y hy
    cases hz
    unfold GoogleSql.Tree.writtenZone at hy
    split at hy
    · obtain ⟨hc, hy⟩ := Option.ite_none_right_eq_some.1 hy
      cases hy
      simp only [Bool.and_eq_true, GoogleSql.Core.isZoneName] at hc
      exact hc.2.1
    · cases hy
  · cases hz

/-- 題名: 渡された変換のどのスクリプトのどの文でも、この仕様の規則が関数の呼び出しの代わりに置いた本体は、呼ばれる関数を、引数の値と、スクリプトが決めた既定のタイムゾーンで計算したものと同じ意味である

この仕様の規則が置き換えたすべての呼び出しについて述べる。解析器が展開する関数（引数に ANY TYPE のあるものと、本体に問い合わせのあるもの）は含まない。関数の本体とは、書かれた TIMESTAMP の定数を
呼び出しに戻した後のもの（`placed`、`statedExpr`）で、戻すことは、この定理の外にある。既定のタイムゾーンによる関数の表（`zoneTable`）は、公式文書から別に作ったもので、書き入れる処理の一覧は使わない。表が文書のとおりであることは信頼する。
前提は、変換が成功したことだけである。

変数:
* `sha` — ハッシュの計算
* `i` — 変換に渡された入力
* `format` — 出力の形式
* `toFile` — ファイルへ書くかどうか
* `d` — 渡された変換 -/
theorem step_calls_mean {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfStatements fun t z => ∃ os ds,
      z.item.original t.env z.before z.answer = .ok (os, ds) ∧
        GoogleSql.Tree.SitesMean t.env z.before.funs (if GoogleSql.Tree.makesFunction (GoogleSql.Tree.unplaced (z.before.placed z.item.sql z.answer)) then none else z.before.zone)
          (z.before.withCalls t.env (GoogleSql.Tree.unplaced (z.before.placed z.item.sql z.answer))).2 ds)) :=
  step_every_statement (fun _ _ hr _ => let ⟨os, ds, _, _, h1, _, _, _, h2⟩ := GoogleSql.Tree.item_called hr; ⟨os, ds, h1, h2⟩) h

end Flowtract.Translate
