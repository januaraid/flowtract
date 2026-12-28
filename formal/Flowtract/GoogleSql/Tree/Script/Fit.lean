import Flowtract.GoogleSql.Tree.Mean
import Flowtract.GoogleSql.Tree.Script.Equiv

/-!
# Flowtract.GoogleSql.Tree.Script.Fit — the real functions fit the translation of scripts

`Helpers` says what the translation needs of the functions it writes into its queries. Here it is shown for `meaning`, the
functions with which the queries of a pipeline are read.

`Names.Right` says when the table that a script changes has contents that the translation may take as they are. The theorems at the
end give it for a script that knows nothing of its table, and for an update of a stored table, whatever other names have moved.
-/

namespace Flowtract.GoogleSql.Tree

open Build

/-- 意味: スクリプトの翻訳が、自分で書き加える関数の名前。 -/
def helperNames : List String :=
  ["GoogleSQL:row_number", "GoogleSQL:$is_null", "GoogleSQL:$greater", "GoogleSQL:length", "GoogleSQL:if", "GoogleSQL:$case_with_value", "GoogleSQL:error", "GoogleSQL:rand", "GoogleSQL:$less"]

/-- 題名: スクリプトの翻訳が使う関数は、外部の処理として宣言されていなければ、GoogleSQL の意味を持つ

変数:
* `D` — 宣言
* `w` — 世界
* `n` — ノードの名前 -/
theorem helpers_meaning {D : Decls} {w : Core.World} {n : String} (hD : ∀ e ∈ D.externs, e.name ∉ helperNames) : Helpers (meaning D w n) := by
  have ext : ∀ {m}, m ∈ helperNames → ∀ k, D.extern? m k = none := fun {m} hm k => by
    rw [Decls.extern?, Option.map_eq_none_iff, List.find?_eq_none]
    intro e he h
    exact hD e he ((of_decide_eq_true (Bool.and_eq_true_iff.1 h).1).1 ▸ hm)
  have callee : ∀ {m}, m ∈ helperNames → scalarCallee D (fn m) = none := fun {m} hm => by
    rw [scalarCallee]
    show (D.extern? m (fn m).sig).bind _ = none
    rw [ext hm]; rfl
  have scalar : ∀ {m} {op : Op}, m ∈ helperNames → freshOf m = none → (∀ t k, calledOp m [] false t k = some op) → ∀ t vs res,
      (meaning D w n).scalar (fn m) [] t vs res ↔ res = op.value w.env vs := fun {m op} hm hf ho t vs res => by
    simp only [meaning, callee hm]
    rw [show (fn m).name = m from rfl, hf]
    simp only [show ∀ t k, calledFor (fn m) [] t k = some op from fun t k => (show _ = calledOp m [] false t k from rfl).trans (ho t k), Option.some.injEq, exists_eq_left']
  have error : opOf "GoogleSQL:error" [] = some (.fn (.builtin (.other .raise))) := by decide +kernel
  refine ⟨fun s res hs => ?_, ?_, fun t v res => ?_, fun t a b res => ?_, fun t b res => ?_, fun t v res => ?_, fun t v res => ?_, ?_, ?_, meaning_whole .., fun b v hv => ?_⟩
  · have h0 : ∀ v, (Core.PosFn.rowNumber.run v s).Out res ↔
        if Core.InInt64 (s.row + 1 : Nat) then res = .ok (some (.int (s.row + 1 : Nat))) else res = .error (.size .rowNumber) := fun v => by
      rw [Core.PosFn.run, hs, ite_eq_left (show Core.PosFn.rowNumber.fits [] = true from rfl)]
      show (Core.sizeDen .rowNumber (s.row + 1)).Out res ↔ _
      unfold Core.sizeDen
      split <;> simp [Core.EDen.Out, Core.EDen.pure]
    rw [← h0 none]
    constructor
    · rintro ⟨-, p, v, hp, h⟩
      cases hp
      exact ((h0 v).trans (h0 none).symm).1 h
    · exact fun h => ⟨ext (by decide) _, .rowNumber, none, rfl, h⟩
  · rintro t rows res ⟨s, sh, f, -, ⟨c, hc, -⟩, -⟩
    rw [show (fn "GoogleSQL:row_number").name = "GoogleSQL:row_number" from rfl, ext (by decide)] at hc
    cases hc
  · exact (scalar (m := "GoogleSQL:$is_null") (op := .fn .isNull) (by decide) rfl (fun _ _ => rfl) t [v] res).trans (by cases v <;> exact Iff.rfl)
  · exact (scalar (m := "GoogleSQL:$greater") (op := .greater true) (by decide) rfl (fun _ _ => rfl) t _ res).trans Iff.rfl
  · exact (scalar (m := "GoogleSQL:$greater") (op := .greater true) (by decide) rfl (fun _ _ => rfl) t _ res).trans Iff.rfl
  · exact (scalar (m := "GoogleSQL:length") (op := .fn .length) (by decide) rfl (fun _ _ => rfl) t _ res).trans (by rw [show (Op.fn .length).value w.env [v] = lengthOf v by cases v with | none => rfl | some d => cases d <;> rfl])
  · exact (scalar (m := "GoogleSQL:error") (op := .fn (.builtin (.other .raise))) (by decide) rfl (fun _ _ => by rw [calledOp, error]; rfl) t _ res).trans
      (by cases v <;> exact Iff.rfl)
  · rintro m ps rs res hm ⟨-, -, -, op, ho, he⟩
    obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 ho
    cases h2
    have hp : ps ∈ partsOf m := mem_partsOf.2 (by rw [show opOf m ps = some op from h1]; rfl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · rw [show partsOf "GoogleSQL:$is_null" = [[]] by decide +kernel, List.mem_singleton] at hp; subst hp; cases h1; exact he
    · rw [show partsOf "GoogleSQL:$greater" = [[]] by decide +kernel, List.mem_singleton] at hp; subst hp; cases h1; exact he
    · rw [show partsOf "GoogleSQL:length" = [[]] by decide +kernel, List.mem_singleton] at hp; subst hp; cases h1; exact he
    · rw [show partsOf "GoogleSQL:error" = [[]] by decide +kernel, List.mem_singleton] at hp; subst hp; cases error.symm.trans h1; exact he
  · refine fun m hm => ⟨fun ⟨_, h⟩ => ?_, fun _ h => h⟩
    rw [callee (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; simp only [helperNames, List.mem_cons]; rcases hm with h | h | h | h | h | h <;> simp [h])] at h
    cases h
  · have rand : ∀ m, Core.FreshFn.rand.Allows (some (.float m)) = true → (meaning D w n).scalar (fn "GoogleSQL:rand") [] (.simple "DOUBLE") [] (.ok (some (.float m))) := fun m hm => by
      simp only [meaning, callee (m := "GoogleSQL:rand") (by decide)]
      rw [show freshOf (fn "GoogleSQL:rand").name = some .rand by decide +kernel]
      exact ⟨_, hm, rfl⟩
    have op : opOf "GoogleSQL:$less" [] = some (.fn .lt) := by decide +kernel
    have less := fun m => scalar (m := "GoogleSQL:$less") (op := .fn .lt) (by decide) rfl (fun _ _ => by rw [calledOp, op]; rfl) boolT [some (.float m), v] (.ok (some (.bool b)))
    cases hv
    cases b
    · exact ⟨_, rand (.ofBits 0x3FE0000000000000) (by decide +kernel), (less _).2 (congrArg (fun b => Except.ok (some (Core.Datum.bool b))) (show false = (Float.Model.ofBits 0x3FE0000000000000).lt (.ofBits 0x3FE0000000000000) by decide +kernel))⟩
    · exact ⟨_, rand (.ofInt 0) (by decide +kernel), (less _).2 (congrArg (fun b => Except.ok (some (Core.Datum.bool b))) (show true = (Float.Model.ofInt 0).lt (.ofBits 0x3FE0000000000000) by decide +kernel))⟩

/-! ## The start of a script -/

/-- 題名: 保存されたテーブルの行は、書き込んだままの値を持つなら、もう一度書き込んでも変わらない

変数:
* `ts` — 列の型
* `rows` — 保存されている行 -/
theorem fits_stored {ts : List Core.SqlType} {rows : List Core.Row} (h : ∀ r ∈ rows, r.length = ts.length ∧ Core.Row.write r ts = some r) :
    Fits ts (· = .ok (rows.map store)) := by
  rintro l hl r hr vs hlen hv
  cases hl
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
  obtain ⟨hul, hw⟩ := h u hu
  have : u = vs := List.ext_getElem? fun i => by
    by_cases hi : i < ts.length
    · exact hv i hi
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  exact this ▸ hw

/-- 題名: 配列を含まない型の列だけのテーブルの行は、もう一度書き込んでも変わらない

変数:
* `ts` — 列の型 -/
theorem fits_plain {ts : List Core.SqlType} (h : ts.all Core.SqlType.storedAsIs = true) (C : Except Core.Err (List Stored) → Prop) : Fits ts C :=
  fun _ _ _ _ vs _ _ => Core.Row.write_asIs h vs

/-- 題名: 列の型を前提にしないスクリプトは、どの内容の上でも始められる

作成と、前の内容を読まない全件更新が、これに当たる。依存先の名前が、実行の後の名前に変わっていてもよい。

変数:
* `T` — 外部の入力テーブル
* `its` — スクリプトより前のノードの内容
* `start` — スクリプトの前に分かっていること -/
theorem right_untyped {T : Tables} {its : List (String × Item)} {start : Names} (h : start.types = []) : start.Right T its := by
  intro n ts hn
  rw [h] at hn; cases hn

/-- 題名: 保存されたテーブルの更新は、その行が書き込んだままの値を持つなら始められる

依存先 `d` の名前が、実行の後の名前に変わっていてもよい。`own` は、対象の前の内容の名前で、スクリプトより前のノードは作らない。

変数:
* `T` — 外部の入力テーブル
* `its` — スクリプトより前のノードの内容
* `start` — スクリプトの前に分かっていること
* `n` — 対象のテーブル
* `own` — 対象の前の内容の名前
* `ts` — 対象の列の型 -/
theorem right_stored {T : Tables} {its : List (String × Item)} {start : Names} {n own : String} {ts : List Core.SqlType}
    (ht : start.types = [(n, ts)]) (hc : start.cur.lookup n = some own) (hi : its.lookup own = none) (hf : Fits ts (T own)) : start.Right T its := by
  intro m us hm
  rw [ht, List.lookup_cons] at hm
  split at hm
  · rename_i he
    obtain rfl : m = n := of_decide_eq_true he
    cases hm
    rw [Names.now_cur hc]
    refine ⟨fun q => (by rw [hi]; exact nofun), fun M l hl => hf l ?_⟩
    have : ∀ {its : List (String × Item)}, its.lookup own = none → ∀ {r}, seen T M its own r → T own r := by
      intro its
      induction its with
      | nil => exact fun _ _ h => h
      | cons x its ih =>
        intro h1 r h2
        rw [List.lookup_cons] at h1
        split at h1
        · cases h1
        · rename_i he
          rw [show seen T M (x :: its) own r = seen T M its own r from ite_eq_right (fun e : own = x.1 => by simp [e] at he)] at h2
          exact ih h1 h2
    exact this hi hl
  · cases hm

/-- **A script starts well** if every table it may change is either its own, with rows that are stored as they were written, or one beside it, without an
array column, which no earlier node makes.

題名: 前からあるテーブルを変えるスクリプトは、自分のテーブルの行が書き込んだままの値を持ち、ほかのテーブルに配列の列が無ければ、始められる

ほかのテーブルは、外部の入力テーブルで、同じ名前のノードは無い。配列を含まない行は、書き込んでも変わらないので、その内容についての前提は要らない。

変数:
* `T` — 外部の入力テーブル
* `its` — スクリプトより前のノードの内容
* `start` — スクリプトの前に分かっていること
* `n` — 対象のテーブル -/
theorem right_start {T : Tables} {its : List (String × Item)} {start : Names} {n : String}
    (h : ∀ m ts, start.types.lookup m = some ts → (m = n ∧ start.cur.lookup n = some n ∧ its.lookup n = none ∧ Fits ts (T n)) ∨
      (start.cur.lookup m = some m ∧ its.lookup m = none ∧ ts.all Core.SqlType.storedAsIs = true)) : start.Right T its := by
  intro m ts hm
  rcases h m ts hm with ⟨rfl, hc, hi, hf⟩ | ⟨hc, hi, hs⟩
  · exact right_stored (start := { start with types := [(m, ts)] }) rfl hc hi hf m ts (by simp)
  · rw [Names.now_cur hc]
    exact ⟨fun q => (by rw [hi]; exact nofun), fun _ => fits_plain hs _⟩

end Flowtract.GoogleSql.Tree
