import Flowtract.GoogleSql.Core.Inputs
import Flowtract.GoogleSql.Core.Established

/-!
# Flowtract.GoogleSql.Core.Cases.KnownFunction — a contract about a built-in function

    SELECT LOWER(country), SAFE.LOWER(country) FROM raw.customers

What Flowtract knows of `LOWER` for a text with other than ASCII characters is that it does not fail and that a text comes back, not which one. The
project adds what it needs: no capital letter from A to Z is left. The contract stands beside what is known. That the result is a text and not NULL
comes from there, and that no capital letter is in it from the contract (`no_capitals`).
-/

namespace Flowtract.GoogleSql.Core.Cases.KnownFunction

/-- 意味: 文字列に、A から Z の大文字が無いこと。 -/
def NoCapital (s : String) : Prop := ∀ c ∈ s.toList, ¬ ('A' ≤ c ∧ c ≤ 'Z')

/-- 意味: `LOWER` の契約。結果の文字列に、A から Z の大文字は残らない。ほかのことは、分かっていることだけによる。 -/
def lowering : Contract where
  callee := { fn := "LOWER" }
  form := .scalar [.string] .string
  allows := fun _ t => ∀ s, t = [[some (.str s)]] → NoCapital s
  about := fun _ => some (.text .lower)

/-- 意味: 国名の列だけを持つ顧客のテーブルと、`LOWER` の契約。 -/
def decls : Decls where
  tables := fun n => if n = "customers" then some [.string] else none
  contracts := [lowering]

/-- 意味: `LOWER(country)` と `SAFE.LOWER(country)` を並べる問い合わせ。 -/
def query : Rel := .project [.call (.builtin (.text .lower)) [.col 0], .safe (.builtin (.text .lower)) [.col 0]] (.scan "customers")
/-- 意味: その問い合わせの結果を持つ、対象のテーブルだけのパイプライン。 -/
def nodes : Closure := [("countries", .table query [.string, .string])]

theorem lower_char (c : Char) : ¬ ('A' ≤ c.toLower ∧ c.toLower ≤ 'Z') := by
  unfold Char.toLower
  split
  · rename_i h
    rintro ⟨h1, h2⟩
    simp only [Char.le_def, UInt32.le_iff_toNat_le, ge_iff_le] at h1 h2 h
    obtain ⟨h3, h4⟩ := h
    simp at h1 h2 h3 h4
    omega
  · rename_i h; exact fun h' => h ⟨h'.1, h'.2⟩

/-- **The contract and what is known hold together**: for a text of ASCII characters the known value has no capital letter, and for another text the
empty one is such a value. -/
theorem realizable : lowering.Realizable := by
  refine Contract.realizable_of_known (f := .text .lower) rfl rfl rfl rfl rfl fun vs ht => ?_
  have known {vs : Row} {r : Except Err Value} (h : (BuiltinFn.text .lower).entry.known vs = some r) :
      TextFact.caseValue Char.toLower TextFact.lowerByte vs = some r := (Option.filter_eq_some_iff.1 h).1
  match vs, ht with
  | [none], _ => exact ⟨fun _ h => (nomatch known h), fun _ => ⟨.ok none, .inr List.mem_cons_self, ⟨fun r hr => by cases List.mem_singleton.1 hr; exact ⟨trivial, trivial⟩, rfl⟩, by rintro s ⟨⟩⟩⟩
  | [], ht | _ :: _ :: _, ht => cases ht <;> contradiction
  | [some d], ht =>
    have hd := Datum.optHasType_iff.1 ht.1 d rfl
    cases d <;> simp only [Datum.HasType] at hd
    rename_i s
    have fits (x : String) : Contract.Shape lowering ⟨[], [[some (.str s)]]⟩ [[some (.str x)]] :=
      ⟨fun r hr => by cases List.mem_singleton.1 hr; exact ⟨Datum.optHasType_iff.2 fun _ e => by cases e; trivial, trivial⟩, rfl⟩
    refine ⟨fun r hr => ?_, fun _ => ⟨.ok (some (.str "")), ⟨by simp, trivial, rfl⟩, fits _, fun x hx => ?_⟩⟩
    · replace hr : TextFact.caseValue Char.toLower TextFact.lowerByte [some (.str s)] = some r := known hr
      simp only [TextFact.caseValue, TextFact.ok] at hr
      split at hr
      · cases hr
        refine ⟨fits _, fun x hx => ?_⟩
        cases hx
        intro c hc
        simp only [String.toList_ofList, List.mem_map] at hc
        obtain ⟨c, -, rfl⟩ := hc
        exact lower_char c
      · cases hr
    · cases hx; exact nofun

/-- 意味: 値が文字列なら、A から Z の大文字が無いこと。 -/
def Lowered (v : Value) : Prop := ∀ s, v = some (.str s) → NoCapital s

/-- 題名: 小文字にした国名に、大文字は残らない -/
def NoCapitals (_ : RunWorld) (_ : Database) (out : Table) : Prop := ∀ r ∈ out, ∃ a b, r = [a, b] ∧ Lowered a ∧ Lowered b

/-- 題名: LOWER の契約のもとで、LOWER と SAFE.LOWER の結果に大文字は残らず、文は失敗しない -/
theorem no_capitals : Closure.Goal decls (fun _ => []) nodes "countries" (fun _ _ => True) NoCapitals := by
  refine Closure.Goal.single (ts := [.string, .string]) (plan := query) (by decide) rfl fun E db hE hf _ _ ch => ?_
  obtain ⟨customers, hc, htc⟩ := hf.typed "customers" _ rfl
  refine ⟨⟨trivial, exprsSafe_static (by decide)⟩, fun he t hp r hr => ?_⟩
  obtain ⟨-, hrows⟩ := Rel.project_rows (o := []) he
  have hr := hp.mem_iff.2 hr
  replace hr := (congrArg (r ∈ ·) hrows).mp hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  match x, htc x ((Rel.scan_rows hc).mem_iff.1 hx) with
  | [v], tv =>
    obtain ⟨h1, h2⟩ := ((hE "countries") lowering List.mem_cons_self).value (f := .text .lower) rfl rfl rfl (vs := [v]) tv
    cases h : (E.at "countries").env.fns.value (.text .lower) [v] with
    | error e => rw [h] at h1; cases h1.2.1
    | ok y =>
      rw [h] at h2
      have low : Lowered y := fun s hs => h2.2 s (by rw [hs])
      refine ⟨y, y, ?_, low, low⟩
      simp [rowOf, exprsOf, Expr.eval, Expr.evalList, EDen.call, EDen.safeCall, EDen.ofRes, EDen.pure, Fn.app, h, Row.full, cellAt, Except.toOption]

/-- 題名: LOWER に契約を加えた例で、検証が成立する

**An established verification**: the types, the contract, a run that meets every premise, and the proof. -/
theorem established : Closure.Established decls (fun _ => []) nodes "countries" (fun _ _ => True) NoCapitals :=
  have sound : decls.Sound := ⟨by simp [decls], fun c hc => by cases List.mem_singleton.1 hc; exact realizable, by decide⟩
  ⟨by decide, sound.distinct, .of_empty sound (by decide) fun _ _ => trivial, no_capitals⟩

end Flowtract.GoogleSql.Core.Cases.KnownFunction
