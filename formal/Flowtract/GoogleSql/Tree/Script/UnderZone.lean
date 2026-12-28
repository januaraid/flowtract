import Flowtract.GoogleSql.Tree.Script.Called
import Flowtract.GoogleSql.Tree.ZoneUse
import Flowtract.GoogleSql.Tree.Read
import Flowtract.GoogleSql.Tree.Calls

/-!
# Flowtract.GoogleSql.Tree.Script.UnderZone — what a body means under a default time zone

The documentation says of `@@time_zone` that it is the time zone of the functions that depend on one and are given none (page "System variables"; the grounds in full: `Meaning.under`). `Meaning.under z` says
exactly this: a call that names no zone and depends on it (`Fn.onZone`) has the outcomes of the same function with the value `z` as its last argument (`Fn.long?`), `TIMESTAMP_BUCKET` without an origin those with the
origin read in that zone (`Fn.bucketLong?`), and a cast between TIMESTAMP and a date, a time or a text those of the function the documentation names for it (`castZone`). A dependent call or cast without
such a form has no outcome, so nothing is said of it by accident.

Which functions depend on the zone, and in which place they take one, is stated in a table of its own, written from the documentation (`zoneTable`). The rewriting has other lists, so a mistake in those makes
the comparison fail. That the table is right is trusted.

Flowtract does not read a body in this way. It writes the zone into the analyzer's answer (`Script.Zoned`, `inZone`) and reads the result. `Expr.zonedB` compares the two, and
`zonedB_both` says what a yes means: the body with the zone written in has the outcomes that the body as it was written has under the zone.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

/-! ## The meaning -/

mutual
/-- 意味: 型のどこかに TIMESTAMP があること。 -/
def Ty.stamped : Ty → Bool
  | .simple k => k == "TIMESTAMP" || k == "TIMESTAMP_PICOS"
  | .array t | .range t => t.stamped
  | .struct fs => Ty.stampedAny fs
  | .enum .. => false
def Ty.stampedAny : List (String × Ty) → Bool
  | [] => false
  | (_, t) :: fs => t.stamped || Ty.stampedAny fs
end

def textTy : Ty := .simple "STRING"

/-- 意味: 呼び出しに実際に書かれた引数の型。省かれた引数は、回数 0 でシグネチャに残るので、数えない。 -/
def Fn.given (f : Fn) : List (Option Ty) := (f.sig.args.filter fun a => decide (1 ≤ a.count)).map (·.type)

/-- 意味: 関数 `f` の、既定のタイムゾーンの使い方。根拠は公式文書から作った表（`zoneTable`）である。書式のある型の変換は、`AT TIME ZONE` を 3 番目の引数とみる（公式文書「Conversion functions」）。表に無ければ「なし」。 -/
def Fn.zoneUse? (f : Fn) : Option ZoneUse := if f.name = castFormatName then some (.stamp 3) else Tree.zoneUse? f.name

/-- 意味: 関数 `f` の呼び出しの形。 -/
def Fn.shape (f : Fn) : CallShape :=
  ⟨(f.sig.args.any fun a => a.type.any Ty.stamped) || f.sig.ret.type.any Ty.stamped, f.given.length, f.given.getLast? == some (some textTy), f.given == [some (.simple "TIMESTAMP")]⟩

/-- 意味: 組み込みの関数の、タイムゾーンを書いていない呼び出しで、結果が既定のタイムゾーンによりうること。表（`zoneTable`）に無い関数は、よりうるものとする。書き入れる処理の一覧（`zoneGrounds` など）は使わない。 -/
def Fn.onZone (f : Fn) : Bool :=
  "GoogleSQL:".toList.isPrefixOf f.name.toList && f.zoneUse?.all (·.depends f.shape)

def zoneArg : SigArg := ⟨"ARG_KIND_EXPR_FIXED", some textTy, 1, none⟩

/-- 意味: 既定のタイムゾーンによる呼び出しの関数を、タイムゾーンを最後の引数に取る形にしたもの。その形が無ければ「なし」。 -/
def Fn.long? (f : Fn) : Option Fn :=
  if f.onZone && f.zoneUse?.bind ZoneUse.place == some (f.given.length + 1) then
    some { f with
      name := if f.name = "GoogleSQL:timestamp" ∧ f.given = [some textTy] then zonedText else f.name
      sig := { f.sig with args := f.sig.args ++ [if f.name = castFormatName then { zoneArg with kind := "" } else zoneArg] } }
  else none

/-- 意味: 起点を省いた `TIMESTAMP_BUCKET` を、起点を最後の引数に取る形にしたもの。ほかの関数では「なし」。 -/
def Fn.bucketLong? (f : Fn) : Option Fn :=
  if f.onZone && f.zoneUse? == some (.origin (f.given.length + 1)) then
    some { f with sig := { f.sig with args := f.sig.args ++ [{ zoneArg with type := some (.simple "TIMESTAMP") }] } }
  else none

/-- 意味: 起点を省いたときの起点を、文字列で書いたもの。 -/
def originText : String := "1950-01-01 00:00:00"

/-- 意味: 型の変換の結果が、既定のタイムゾーンによりうること。 -/
def castOnZone (a t : Ty) : Bool := decide (a ≠ t) && (a.stamped || t.stamped)

/-- 意味: TIMESTAMP と、日付、時刻、文字列の間の変換と同じことをする、タイムゾーンを取る関数。 -/
def castZone (a t : Ty) : Option String := match a, t with
  | .simple "TIMESTAMP", .simple "DATE" => some "GoogleSQL:date"
  | .simple "TIMESTAMP", .simple "DATETIME" => some "GoogleSQL:datetime"
  | .simple "TIMESTAMP", .simple "TIME" => some "GoogleSQL:time"
  | .simple "TIMESTAMP", .simple "STRING" => some "GoogleSQL:string"
  | .simple "DATE", .simple "TIMESTAMP" | .simple "DATETIME", .simple "TIMESTAMP" => some "GoogleSQL:timestamp"
  | .simple "STRING", .simple "TIMESTAMP" => some zonedText
  | _, _ => none

/-- 意味: `castZone` の関数の、型 `a` の値とタイムゾーンを取り、型 `t` の値を返すもの。`safe` なら、失敗を NULL にする。 -/
def zoneCast (n : String) (a t : Ty) (safe : Bool) : Fn := ⟨n, ⟨[{ zoneArg with type := some a }, zoneArg], { zoneArg with type := some t }, 0, none⟩, safe⟩

/-- 意味: 意味 `M` で、起点を省いた `TIMESTAMP_BUCKET` の起点、つまりタイムゾーン `z` で読んだ 1950-01-01 00:00:00 に許される結果。 -/
def Meaning.Origin (M : Meaning) (z : Value) (o : Except Err Value) : Prop :=
  M.scalar (zoneCast zonedText textTy (.simple "TIMESTAMP") false) [] (.simple "TIMESTAMP") [some (.str originText), z] o

/-- **The meaning under a default time zone.** Ground: the page "System variables", `@@time_zone`: "the default time zone to use in time zone-dependent SQL functions, when a time zone is not specified as an
argument", and, once it is set, "the chosen time zone will apply to all date/time expressions". Of the functions themselves the entries of TIMESTAMP, DATE, DATETIME, TIME, CURRENT_DATE, DATE_TRUNC, DATETIME_TRUNC
and TIMESTAMP_TRUNC name the default time zone. Those of FORMAT_TIMESTAMP, STRING, EXTRACT, CURRENT_DATETIME and CURRENT_TIME only say that a zone can be given, and that of PARSE_TIMESTAMP names the default only for the
parts of a time that the text leaves out: for them the ground is the page above. The entry of TIMESTAMP_BUCKET says that `1950-01-01 00:00:00` is the origin if none is given and names no zone for it; that it is
that time in the default time zone was observed (`bucketName`) and agrees with "all date/time expressions".

意味: 既定のタイムゾーンが `z` であるときの、関数の意味。タイムゾーンを書いていない呼び出しは、`z` を最後の引数に加えた呼び出しと同じ結果を許す。起点を省いた `TIMESTAMP_BUCKET` は、
起点（`Meaning.Origin`）を最後の引数に加えた呼び出しと同じ結果を許し、起点の計算が失敗すれば、その失敗を許す。 -/
def Meaning.under (M : Meaning) (z : Value) : Meaning :=
  { M with
    scalar := fun f ps t vs res => if f.onZone then (∃ g, f.long? = some g ∧ M.scalar g ps t (vs ++ [z]) res) ∨
        ∃ g o, f.bucketLong? = some g ∧ M.Origin z o ∧ match o with
          | .ok w => M.scalar g ps t (vs ++ [w]) res
          | .error e => res = .error e
      else M.scalar f ps t vs res
    form := fun f ps rs res => if f.onZone then (∃ g, f.long? = some g ∧ M.form g ps (rs ++ [.ok z]) res) ∨
        ∃ g o, f.bucketLong? = some g ∧ M.Origin z o ∧ (M.form g ps (rs ++ [o]) res ∨ ∃ e, o = .error e ∧ res = .error e)
      else M.form f ps rs res
    cast := fun a t s v res => if castOnZone a t then ∃ n, castZone a t = some n ∧ M.scalar (zoneCast n a t s) [] t [v, z] res else M.cast a t s v res
    apart := fun f => M.apart ((f.long?.or f.bucketLong?).getD f) }

/-- 意味: タイムゾーン `z` で読んだ 1950-01-01 00:00:00 の計算が、失敗しないこと。 -/
def Meaning.OriginHolds (M : Meaning) (z : Value) : Prop := ∀ e, ¬M.Origin z (.error e)

/-- What is computed apart inside a function belongs to the functions of a script (`Meaning.reading`), whose names are others.

意味: GoogleSQL の関数の中に、呼び出しを囲む式とは別に計算される部分が無いこと。スクリプトの関数の中にはあってよい。 -/
class Meaning.EngineWhole (M : Meaning) : Prop where
  inside : ∀ f is, M.inside f is → "GoogleSQL:".toList.isPrefixOf f.name.toList = false

instance (M : Meaning) [h : M.Whole] : M.EngineWhole := ⟨fun f is hi => absurd hi (h.inside f is)⟩

theorem onZone_engine {f : Fn} (h : f.onZone = true) : "GoogleSQL:".toList.isPrefixOf f.name.toList = true := (Bool.and_eq_true_iff.1 h).1

/-- No part inside a function is a function that depends on the zone. -/
theorem inside_offZone (f : Fn) : f.inside.onZone = false := by
  have : "GoogleSQL:".toList.isPrefixOf f.inside.name.toList = false := by
    simp only [Fn.inside, String.toList_append]
    rfl
  unfold Fn.onZone; rw [this]; rfl

/-- 意味: 型の変換の代わりになる関数が、引数の値で決まる結果だけを持つこと。引数の結果の並びに対する規則も、契約も持たない。 -/
def Meaning.PlainCasts (M : Meaning) : Prop :=
  ∀ f : Fn, f.name ∈ ["GoogleSQL:date", "GoogleSQL:datetime", "GoogleSQL:time", "GoogleSQL:string", "GoogleSQL:timestamp", zonedText] → (∀ ps rs res, ¬M.form f ps rs res) ∧ ¬M.apart f

theorem long_ordinary {f g : Fn} (h : f.long? = some g) : f.onZone = true ∧ f.name ∉ lazyNames ∧ g.name ∉ lazyNames := by
  unfold Fn.long? at h
  split at h
  · rename_i h1
    rw [Bool.and_eq_true, beq_iff_eq] at h1
    have h2 : f.name ∉ lazyNames := fun hm => by
      have : ∀ n ∈ lazyNames, n ≠ castFormatName ∧ (Tree.zoneUse? n).bind ZoneUse.place = none := by decide +kernel
      rw [Fn.zoneUse?, ite_eq_right (this _ hm).1, (this _ hm).2] at h1; cases h1.2
    cases h
    refine ⟨h1.1, h2, ?_⟩
    dsimp only
    split
    · decide
    · exact h2
  · cases h

theorem long_engine {f g : Fn} (h : f.long? = some g) : "GoogleSQL:".toList.isPrefixOf g.name.toList = true := by
  have hf := onZone_engine (long_ordinary h).1
  unfold Fn.long? at h
  split at h
  · cases h
    dsimp only
    split
    · decide
    · exact hf
  · cases h

theorem long_bucket {f g : Fn} (h : f.long? = some g) : f.bucketLong? = none := by
  unfold Fn.long? at h
  split at h
  · rename_i h1
    rw [Bool.and_eq_true, beq_iff_eq] at h1
    unfold Fn.bucketLong?
    split
    · rename_i h2
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      rw [h2.2] at h1; cases h1.2
    · rfl
  · cases h

theorem bucket_long {f g : Fn} (h : f.bucketLong? = some g) : f.long? = none := by
  cases h1 : f.long? with
  | none => rfl
  | some _ => rw [long_bucket h1] at h; cases h

theorem bucket_ordinary {f g : Fn} (h : f.bucketLong? = some g) : f.onZone = true ∧ f.name ∉ lazyNames ∧ g.name ∉ lazyNames := by
  unfold Fn.bucketLong? at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have h2 : f.name ∉ lazyNames := fun hm => by
      have : ∀ n ∈ lazyNames, n ≠ castFormatName ∧ (Tree.zoneUse? n = some .never ∨ Tree.zoneUse? n = some .plain) := by decide +kernel
      rw [Fn.zoneUse?, ite_eq_right (this _ hm).1] at h1
      rcases (this _ hm).2 with h3 | h3 <;> rw [h3] at h1 <;> cases h1.2
    cases h
    exact ⟨h1.1, h2, h2⟩
  · cases h

theorem bucket_engine {f g : Fn} (h : f.bucketLong? = some g) : "GoogleSQL:".toList.isPrefixOf g.name.toList = true := by
  have hf := onZone_engine (bucket_ordinary h).1
  unfold Fn.bucketLong? at h
  split at h
  · cases h; exact hf
  · cases h

theorem castZone_ordinary {a t : Ty} {n : String} (h : castZone a t = some n) :
    n ∉ lazyNames ∧ n ∈ ["GoogleSQL:date", "GoogleSQL:datetime", "GoogleSQL:time", "GoogleSQL:string", "GoogleSQL:timestamp", zonedText] := by
  unfold castZone at h
  split at h <;> cases h <;> decide

/-! ## Outcomes that go over from one meaning to another -/

/-- 意味: 意味 `M`、行 `o` と `r` の下で式 `a` に許される結果が、意味 `M'`、行 `o'` と `r'` の下で式 `b` にも許されること。 -/
structure Onto (x : Ctx) (M : Meaning) (o r : Asn) (M' : Meaning) (o' r' : Asn) (a b : Expr) : Prop where
  type : a.type = b.type
  part : partOf a = partOf b
  ev : ∀ {res}, Expr.Ev M x o r a res → Expr.Ev M' x o' r' b res
  apart : ∀ {e}, (∃ p, Apart M a p ∧ Expr.Ev M x o r p (.error e)) → ∃ p, Apart M' b p ∧ Expr.Ev M' x o' r' p (.error e)

variable {M M' : Meaning} {x : Ctx} {o r o' r' : Asn}

theorem into_values {as bs : List Expr} (h : Each (Onto x M o r M' o' r') as bs) :
    Each (Onto x M o r M' o' r') (valueArgs as) (valueArgs bs) ∧ as.filterMap partOf = bs.filterMap partOf := by
  induction h using Each.ind with
  | nil => exact ⟨trivial, rfl⟩
  | cons a _ ih =>
    refine ⟨?_, by simp only [List.filterMap_cons, a.part, ih.2]⟩
    have ih := ih.1
    simp only [valueArgs, List.filter_cons, a.part] at ih ⊢
    split
    · exact ⟨a, ih⟩
    · exact ih

theorem Exprs.Ev.onto {as bs : List Expr} {res} (h : Each (Onto x M o r M' o' r') as bs) (hv : Exprs.Ev M x o r as res) : Exprs.Ev M' x o' r' bs res := by
  induction h using Each.ind generalizing res with
  | nil => cases hv with
    | nil => exact .nil
    | err h _ => cases h
  | cons a e ih => cases hv with
    | cons h1 h2 => exact .cons (a.ev h1) (ih h2)
    | err h1 h2 => obtain ⟨b, hb, hr⟩ := Each.to_mem (Each.cons a e) _ h1; exact .err hb (hr.ev h2)

theorem Operands.Ev.onto {as bs : List Expr} {rs} (h : Each (Onto x M o r M' o' r') as bs) (hv : Operands.Ev M x o r as rs) : Operands.Ev M' x o' r' bs rs := by
  induction h using Each.ind generalizing rs with
  | nil => cases hv; exact .nil
  | cons a _ ih => cases hv with | cons h1 h2 => exact .cons (a.ev h1) (ih h2)

theorem FirstNonNull.Ev.onto {as bs : List Expr} {res} (h : Each (Onto x M o r M' o' r') as bs) (hv : FirstNonNull.Ev M x o r as res) : FirstNonNull.Ev M' x o' r' bs res := by
  induction h using Each.ind generalizing res with
  | nil => cases hv; exact .nil
  | cons a _ ih => cases hv with
    | found h1 => exact .found (a.ev h1)
    | next h1 h2 => exact .next (a.ev h1) (ih h2)
    | err h1 => exact .err (a.ev h1)

theorem Case.Ev.onto : ∀ {as bs : List Expr} {v res}, Each (Onto x M o r M' o' r') as bs → Case.Ev M x o r v as res → Case.Ev M' x o' r' v bs res
  | [_], [_], _, _, ⟨a, _⟩, .else h => .else (a.ev h)
  | _ :: _ :: _, _ :: _ :: _, _, _, ⟨a, b, _⟩, .hit h1 h2 h3 => .hit (a.ev h1) h2 (b.ev h3)
  | _ :: _ :: _, _ :: _ :: _, _, _, ⟨a, _, c⟩, .miss h1 h2 h3 => .miss (a.ev h1) h2 (Case.Ev.onto c h3)
  | _ :: _ :: _, _ :: _ :: _, _, _, ⟨a, _, _⟩, .err h1 => .err (a.ev h1)
  | _ :: _ :: _, _ :: _ :: _, _, _, ⟨a, _, _⟩, .bad h1 h2 => .bad (a.ev h1) h2

theorem call_goes {f : Fn} (t : Ty) (hs : ∀ ps vs res, M.scalar f ps t vs res → M'.scalar f ps t vs res) (hf : ∀ ps rs res, M.form f ps rs res → M'.form f ps rs res)
    {as bs : List Expr} (h : Each (Onto x M o r M' o' r') as bs) {res} (h0 : Expr.Ev M x o r (.call f t as) res) : Expr.Ev M' x o' r' (.call f t bs) res := by
  obtain ⟨hv, hp⟩ := into_values h
  cases h0 with
  | call h1 h2 h3 => exact .call h1 (h2.onto hv) (hp ▸ hs _ _ _ h3)
  | callErr h1 h2 => exact .callErr h1 (h2.onto hv)
  | callForm h1 h2 h3 => exact .callForm h1 (h2.onto hv) (hp ▸ hf _ _ _ h3)
  | conn h1 h2 h3 => exact .conn h1 (h2.onto h) h3
  | connBad h1 h2 h3 h4 => exact .connBad h1 (h2.onto h) h3 h4
  | ifTrue h1 h2 h3 => match bs, h with
    | [_, _, _], ⟨a, b, _, _⟩ => exact .ifTrue h1 (a.ev h2) (b.ev h3)
  | ifElse h1 h2 h3 h4 => match bs, h with
    | [_, _, _], ⟨a, _, c, _⟩ => exact .ifElse h1 (a.ev h2) h3 (c.ev h4)
  | ifErr h1 h2 => match bs, h with
    | [_, _, _], ⟨a, _, _, _⟩ => exact .ifErr h1 (a.ev h2)
  | ifBad h1 h2 h3 => match bs, h with
    | [_, _, _], ⟨a, _, _, _⟩ => exact .ifBad h1 (a.ev h2) h3
  | first h1 h2 => exact .first h1 (h2.onto h)
  | caseNo h1 h2 => exact .caseNo h1 (h2.onto h)
  | caseWith h1 h2 h3 => match bs, h with
    | _ :: _, ⟨a, as⟩ => exact .caseWith h1 (a.ev h2) (h3.onto as)
  | caseErr h1 h2 => match bs, h with
    | _ :: _, ⟨a, as⟩ => exact .caseErr h1 (a.ev h2)
  | early h1 h2 h3 h4 =>
    obtain ⟨b, hb, hr⟩ := Each.to_mem hv _ h2
    obtain ⟨p', h5, h6⟩ := hr.apart ⟨_, h3, h4⟩
    exact .early h1 hb h5 h6

theorem inside_values {as bs : List Expr} (h : Each (Onto x M o r M' o' r') (valueArgs as) (valueArgs bs)) (is : List Nat) :
    Each (Onto x M o r M' o' r') (insideArgs is as) (insideArgs is bs) := by
  have same : ∀ l : List Nat, Each (Onto x M o r M' o' r') (l.map fun i : Nat => Expr.lit (.simple "INT64") (.enum i) false 0) (l.map fun i : Nat => .lit (.simple "INT64") (.enum i) false 0) := by
    intro l
    induction l with
    | nil => trivial
    | cons a l ih => exact ⟨⟨rfl, rfl, fun h => (by cases h with | lit h => exact .lit h), fun ⟨_, h, _⟩ => by cases h⟩, ih⟩
  have at' : ∀ {l m : List Expr}, Each (Onto x M o r M' o' r') l m → ∀ i : Nat, (l[i]? = none ∧ m[i]? = none) ∨ ∃ a b, l[i]? = some a ∧ m[i]? = some b ∧ Onto x M o r M' o' r' a b := by
    intro l m h
    induction h using Each.ind with
    | nil => intro i; exact .inl ⟨by simp, by simp⟩
    | cons a _ ih => intro i; cases i with
      | zero => exact .inr ⟨_, _, rfl, rfl, a⟩
      | succ i => simpa using ih i
  have pick : ∀ l : List Nat, Each (Onto x M o r M' o' r') (l.filterMap ((valueArgs as)[·]?)) (l.filterMap ((valueArgs bs)[·]?)) := by
    intro l
    induction l with
    | nil => trivial
    | cons i l ih =>
      rcases at' h i with ⟨h1, h2⟩ | ⟨a, b, h1, h2, h3⟩
      · simpa only [List.filterMap_cons, h1, h2] using ih
      · simp only [List.filterMap_cons, h1, h2]; exact ⟨h3, ih⟩
  exact Each.app (same _) (pick is)

/-- One call of the same function. -/
theorem call_onto {f : Fn} (t : Ty) (hs : ∀ ps vs res, M.scalar f ps t vs res → M'.scalar f ps t vs res) (hf : ∀ ps rs res, M.form f ps rs res → M'.form f ps rs res)
    (ha : M.apart f → M'.apart f) (hi : ∀ is, M.inside f is → M'.inside f is ∧ (∀ ps vs res, M.scalar f.inside ps t vs res → M'.scalar f.inside ps t vs res) ∧
      ∀ ps rs res, M.form f.inside ps rs res → M'.form f.inside ps rs res) {as bs : List Expr} (h : Each (Onto x M o r M' o' r') as bs) : Onto x M o r M' o' r' (.call f t as) (.call f t bs) := by
  have hv := (into_values h).1
  refine ⟨rfl, rfl, call_goes t hs hf h, ?_⟩
  rintro e ⟨p, h1, h2⟩
  cases h1 with
  | extern h3 => exact ⟨_, .extern (ha h3), call_goes t hs hf h h2⟩
  | call h3 h4 =>
    obtain ⟨b, hb, hr⟩ := Each.to_mem hv _ h3
    obtain ⟨p', h5, h6⟩ := hr.apart ⟨p, h4, h2⟩
    exact ⟨p', .call hb h5, h6⟩
  | inside h3 => exact ⟨_, .inside (hi _ h3).1, call_goes t (hi _ h3).2.1 (hi _ h3).2.2 (inside_values hv _) h2⟩

theorem cast_onto (t : Ty) {a b : Expr} (s : Bool) (hc : ∀ v res, M.cast a.type t s v res → M'.cast a.type t s v res) (h : Onto x M o r M' o' r' a b) :
    Onto x M o r M' o' r' (.cast t a s) (.cast t b s) := by
  refine ⟨rfl, rfl, fun hv => ?_, ?_⟩
  · cases hv with
    | cast h1 h2 => exact .cast (h.ev h1) (h.type ▸ hc _ _ h2)
    | castErr h1 => exact .castErr (h.ev h1)
  · rintro e ⟨p, h1, h2⟩
    cases h1 with
    | cast h1 => obtain ⟨p', h5, h6⟩ := h.apart ⟨p, h1, h2⟩; exact ⟨p', .cast h5, h6⟩

theorem getField_onto (t : Ty) {a b : Expr} (i : Nat) (h : Onto x M o r M' o' r' a b) : Onto x M o r M' o' r' (.getField t a i) (.getField t b i) := by
  refine ⟨rfl, rfl, fun hv => ?_, ?_⟩
  · cases hv with
    | getField h1 h2 => exact .getField (h.ev h1) h2
    | getNull h1 => exact .getNull (h.ev h1)
    | getBad h1 h2 => exact .getBad (h.ev h1) h2
    | getErr h1 => exact .getErr (h.ev h1)
  · rintro e ⟨p, h1, h2⟩
    cases h1 with
    | getField h1 => obtain ⟨p', h5, h6⟩ := h.apart ⟨p, h1, h2⟩; exact ⟨p', .getField h5, h6⟩

theorem withExpr_onto (t : Ty) (vs ws : List (Col × Expr)) (c d : Expr) {a b : Expr} (h : Onto x M o r M' o' r' a b) :
    Onto x M o r M' o' r' (.withExpr t vs c a) (.withExpr t ws d b) := by
  refine ⟨rfl, rfl, fun hv => ?_, ?_⟩
  · cases hv with | withExpr h1 => exact .withExpr (h.ev h1)
  · rintro e ⟨p, h1, h2⟩
    cases h1 with
    | withExpr h1 => obtain ⟨p', h5, h6⟩ := h.apart ⟨p, h1, h2⟩; exact ⟨p', .withExpr h5, h6⟩

theorem makeStruct_onto (t : Ty) {as bs : List Expr} (h : Each (Onto x M o r M' o' r') as bs) : Onto x M o r M' o' r' (.makeStruct t as) (.makeStruct t bs) := by
  refine ⟨rfl, rfl, fun hv => ?_, ?_⟩
  · cases hv with
    | makeStruct h1 => exact .makeStruct (h1.onto h)
    | makeErr h1 => exact .makeErr (h1.onto h)
  · rintro e ⟨p, h1, h2⟩
    cases h1 with
    | makeStruct h0 h1 =>
      obtain ⟨b, hb, hr⟩ := Each.to_mem h _ h0
      obtain ⟨p', h5, h6⟩ := hr.apart ⟨p, h1, h2⟩; exact ⟨p', .makeStruct hb h5, h6⟩

theorem lit_onto (t : Ty) (l : Lit) (b : Bool) (i : Int) : Onto x M o r M' o' r' (.lit t l b i) (.lit t l b i) := by
  refine ⟨rfl, rfl, fun h => ?_, ?_⟩
  · cases h with | lit h => exact .lit h
  · rintro e ⟨p, h, -⟩; cases h

theorem subquery_onto' (t : Ty) (k : String) {ps qs : List (Col × Bool)} {s s' : Scan} (hh : s.head = s'.head)
    (h : ∀ p, Params o r ps p → ∃ p', Params o' r' qs p' ∧ ∀ res, Scan.Ev M x p s res → Scan.Ev M' x p' s' res) :
    Onto x M o r M' o' r' (.subquery t k ps none s) (.subquery t k qs none s') := by
  have ev : ∀ {res}, Expr.Ev M x o r (.subquery t k ps none s) res → Expr.Ev M' x o' r' (.subquery t k qs none s') res := by
    intro res hv
    cases hv with
    | «exists» h1 h2 => obtain ⟨_, h3, h4⟩ := h _ h1; exact .exists h3 (h4 _ h2)
    | scalarNone h1 h2 => obtain ⟨_, h3, h4⟩ := h _ h1; exact .scalarNone h3 (h4 _ h2)
    | scalarOne h1 h2 hv => obtain ⟨_, h3, h4⟩ := h _ h1; exact .scalarOne h3 (h4 _ h2) (hh ▸ hv)
    | scalarMany h1 h2 => obtain ⟨_, h3, h4⟩ := h _ h1; exact .scalarMany h3 (h4 _ h2)
    | array h1 h2 hv => obtain ⟨_, h3, h4⟩ := h _ h1; exact .array h3 (h4 _ h2) (hh ▸ hv)
    | arrayMany h1 h2 hv => obtain ⟨_, h3, h4⟩ := h _ h1; exact .arrayMany h3 (h4 _ h2) hv
    | subErr h1 h2 => obtain ⟨_, h3, h4⟩ := h _ h1; exact .subErr h3 (h4 _ h2)
  refine ⟨rfl, rfl, ev, ?_⟩
  rintro e ⟨p, h1, h2⟩
  cases h1 with | sub => exact ⟨_, .sub, ev h2⟩

theorem computed_onto {cs ds : List (Col × Expr)} (hc : cs.map (·.1.id) = ds.map (·.1.id)) (h : ∀ q, Each (Onto x M o q M' o' q) (cs.map (·.2)) (ds.map (·.2))) :
    ∀ {l res}, Computed.Ev M x o cs l res → Computed.Ev M' x o' ds l res
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => by rw [hc]; exact .cons (h1.onto (h _)) (computed_onto hc h h2)
  | _, _, .err h1 h2 => .err h1 (h2.onto (h _))

/-! ## The zone as one more argument -/

theorem exprs_last {z : Expr} {v : Value} (hz : ∀ res, Expr.Ev M x o r z res ↔ res = .ok v) : ∀ {bs : List Expr} {res},
    Exprs.Ev M x o r (bs ++ [z]) res ↔ (∃ vs, Exprs.Ev M x o r bs (.ok vs) ∧ res = .ok (vs ++ [v])) ∨ ∃ e, Exprs.Ev M x o r bs (.error e) ∧ res = .error e
  | [], res => by
    constructor
    · intro h
      cases h with
      | cons h1 h2 => cases (hz _).1 h1; cases h2; exact .inl ⟨[], .nil, rfl⟩
      | err h1 h2 => cases List.mem_singleton.1 h1; cases (hz _).1 h2
    · rintro (⟨vs, h, rfl⟩ | ⟨e, h, rfl⟩)
      · cases h; exact .cons ((hz _).2 rfl) .nil
      · cases h with | err h _ => cases h
  | b :: bs, res => by
    have ih := fun res => exprs_last hz (bs := bs) (res := res)
    constructor
    · intro h
      cases h with
      | cons h1 h2 =>
        rcases (ih _).1 h2 with ⟨vs, h3, h4⟩ | ⟨e, _, h4⟩
        · cases h4; exact .inl ⟨_, .cons h1 h3, rfl⟩
        · cases h4
      | err h1 h2 =>
        rcases List.mem_cons.1 h1 with rfl | h1
        · exact .inr ⟨_, .err List.mem_cons_self h2, rfl⟩
        · rcases List.mem_append.1 h1 with h1 | h1
          · exact .inr ⟨_, .err (List.mem_cons_of_mem _ h1) h2, rfl⟩
          · cases List.mem_singleton.1 h1; cases (hz _).1 h2
    · rintro (⟨vs, h, rfl⟩ | ⟨e, h, rfl⟩)
      · cases h with | cons h1 h2 => exact .cons h1 ((ih _).2 (.inl ⟨_, h2, rfl⟩))
      · cases h with | err h1 h2 => exact .err (List.mem_append_left (as := b :: bs) _ h1) h2

theorem operands_last {z : Expr} {v : Value} (hz : ∀ res, Expr.Ev M x o r z res ↔ res = .ok v) : ∀ {bs : List Expr} {rs},
    Operands.Ev M x o r (bs ++ [z]) rs ↔ ∃ rs', Operands.Ev M x o r bs rs' ∧ rs = rs' ++ [.ok v]
  | [], rs => by
    constructor
    · intro h; cases h with | cons h1 h2 => cases (hz _).1 h1; cases h2; exact ⟨[], .nil, rfl⟩
    · rintro ⟨rs', h, rfl⟩; cases h; exact .cons ((hz _).2 rfl) .nil
  | b :: bs, rs => by
    have ih := fun rs => operands_last hz (bs := bs) (rs := rs)
    constructor
    · intro h; cases h with | cons h1 h2 => obtain ⟨rs', h3, rfl⟩ := (ih _).1 h2; exact ⟨_, .cons h1 h3, rfl⟩
    · rintro ⟨rs', h, rfl⟩; cases h with | cons h1 h2 => exact .cons h1 ((ih _).2 ⟨_, h2, rfl⟩)

/-- 意味: 式 `z` の結果が、いつも値 `v` だけで、中に別に計算する部分が無いこと。 -/
structure ZoneValue (M : Meaning) (x : Ctx) (o r : Asn) (z : Expr) (v : Value) : Prop where
  ev : ∀ res, Expr.Ev M x o r z res ↔ res = .ok v
  part : partOf z = none
  apart : ∀ p, ¬Apart M z p

theorem values_last {z : Expr} (hz : partOf z = none) (bs : List Expr) : valueArgs (bs ++ [z]) = valueArgs bs ++ [z] ∧ (bs ++ [z]).filterMap partOf = bs.filterMap partOf := by
  simp [valueArgs, hz]

/-- A call that names no zone, and the same call with the zone written in. -/
theorem long_onto [hW : M.EngineWhole] {f g : Fn} {v : Value} (hg : f.long? = some g) (t : Ty) {as bs : List Expr} {z : Expr} (hz : ZoneValue M x o' r' z v)
    (h : Each (Onto x (M.under v) o r M o' r') as bs) : Onto x (M.under v) o r M o' r' (.call f t as) (.call g t (bs ++ [z])) := by
  obtain ⟨hon, hf, hl⟩ := long_ordinary hg
  obtain ⟨hv, hp⟩ := into_values h
  obtain ⟨e1, e2⟩ := values_last hz.part bs
  have ev : ∀ {res}, Expr.Ev (M.under v) x o r (.call f t as) res → Expr.Ev M x o' r' (.call g t (bs ++ [z])) res := by
    intro res h0
    have no {p : Prop} (hn : f.name ∈ lazyNames) : p := absurd hn hf
    cases h0 with
    | call _ h2 h3 =>
      simp only [Meaning.under, hon, ite_true, hg, long_bucket hg, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, exists_false, or_false] at h3
      exact .call hl (by rw [e1]; exact (exprs_last hz.ev).2 (.inl ⟨_, h2.onto hv, rfl⟩)) (by rw [e2, ← hp]; exact h3)
    | callErr _ h2 => exact .callErr hl (by rw [e1]; exact (exprs_last hz.ev).2 (.inr ⟨_, h2.onto hv, rfl⟩))
    | callForm _ h2 h3 =>
      simp only [Meaning.under, hon, ite_true, hg, long_bucket hg, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, exists_false, or_false] at h3
      exact .callForm hl (by rw [e1]; exact (operands_last hz.ev).2 ⟨_, h2.onto hv, rfl⟩) (by rw [e2, ← hp]; exact h3)
    | conn h1 => exact no (by rcases h1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [show f.name = _ from h] <;> decide)
    | connBad h1 => exact no (by rcases h1 with h | h <;> rw [show f.name = _ from h] <;> decide)
    | ifTrue h1 | ifElse h1 | ifErr h1 | ifBad h1 | caseNo h1 | caseWith h1 | caseErr h1 => exact no (by rw [h1]; decide)
    | first h1 => exact no (by rcases h1 with h | h <;> rw [h] <;> decide)
    | early h1 => exact no h1
  refine ⟨rfl, rfl, ev, ?_⟩
  rintro e ⟨p, h1, h2⟩
  cases h1 with
  | extern h =>
    simp only [Meaning.under, hg, Option.some_or, Option.getD_some] at h
    exact ⟨_, .extern h, ev h2⟩
  | call h3 h4 =>
    obtain ⟨b, hb, hr⟩ := Each.to_mem hv _ h3
    obtain ⟨p', h5, h6⟩ := hr.apart ⟨p, h4, h2⟩
    exact ⟨p', .call (by rw [e1]; exact List.mem_append_left _ hb) h5, h6⟩
  | inside h3 => exact absurd (onZone_engine hon) (by rw [hW.inside f _ h3]; decide)

theorem long_from [hW : M.EngineWhole] {f g : Fn} {v : Value} (hg : f.long? = some g) (t : Ty) {as bs : List Expr} {z : Expr} (hz : ZoneValue M x o' r' z v)
    (h : Each (Onto x M o' r' (M.under v) o r) bs as) : Onto x M o' r' (M.under v) o r (.call g t (bs ++ [z])) (.call f t as) := by
  obtain ⟨hon, hf, hl⟩ := long_ordinary hg
  obtain ⟨hv, hp⟩ := into_values h
  obtain ⟨e1, e2⟩ := values_last hz.part bs
  have ev : ∀ {res}, Expr.Ev M x o' r' (.call g t (bs ++ [z])) res → Expr.Ev (M.under v) x o r (.call f t as) res := by
    intro res h0
    have no {p : Prop} (hn : g.name ∈ lazyNames) : p := absurd hn hl
    have err {e : Err} (h2 : Exprs.Ev M x o' r' (valueArgs (bs ++ [z])) (.error e)) : Expr.Ev (M.under v) x o r (.call f t as) (.error e) := by
      rw [e1] at h2
      rcases (exprs_last hz.ev).1 h2 with ⟨_, _, h4⟩ | ⟨_, h3, h4⟩
      · cases h4
      · cases h4; exact .callErr hf (h3.onto hv)
    generalize hc : bs ++ [z] = cs at h0
    cases h0 with
    | call _ h2 h3 =>
      subst hc
      rw [e1] at h2
      rcases (exprs_last hz.ev).1 h2 with ⟨_, h4, h5⟩ | ⟨_, _, h5⟩
      · cases h5
        refine .call hf (h4.onto hv) ?_
        simp only [Meaning.under, hon, ite_true, hg, long_bucket hg, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, exists_false, or_false]
        rwa [e2, hp] at h3
      · cases h5
    | callErr _ h2 => subst hc; exact err h2
    | callForm _ h2 h3 =>
      subst hc
      rw [e1] at h2
      obtain ⟨_, h4, rfl⟩ := (operands_last hz.ev).1 h2
      refine .callForm hf (h4.onto hv) ?_
      simp only [Meaning.under, hon, ite_true, hg, long_bucket hg, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, exists_false, or_false]
      rwa [e2, hp] at h3
    | conn h1 => exact no (by rcases h1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [show g.name = _ from h] <;> decide)
    | connBad h1 => exact no (by rcases h1 with h | h <;> rw [show g.name = _ from h] <;> decide)
    | ifTrue h1 | ifElse h1 | ifErr h1 | ifBad h1 | caseNo h1 | caseWith h1 | caseErr h1 => exact no (by rw [h1]; decide)
    | first h1 => exact no (by rcases h1 with h | h <;> rw [h] <;> decide)
    | early h1 => exact no h1
  refine ⟨rfl, rfl, ev, ?_⟩
  rintro e ⟨p, h1, h2⟩
  cases h1 with
  | extern h => exact ⟨_, .extern (by simpa only [Meaning.under, hg, Option.some_or, Option.getD_some] using h), ev h2⟩
  | call h3 h4 =>
    rw [e1, List.mem_append, List.mem_singleton] at h3
    rcases h3 with h3 | rfl
    · obtain ⟨b, hb, hr⟩ := Each.to_mem hv _ h3
      obtain ⟨p', h5, h6⟩ := hr.apart ⟨p, h4, h2⟩
      exact ⟨p', .call hb h5, h6⟩
    · exact absurd h4 (hz.apart p)
  | inside h3 => exact absurd (long_engine hg) (by rw [hW.inside g _ h3]; decide)

/-! ## The origin of TIMESTAMP_BUCKET as one more argument -/

/-- 意味: 式 `z` に許される結果が、タイムゾーン `v` での起点に許される結果だけで、中に別に計算する部分が無いこと。 -/
structure OriginValue (M : Meaning) (x : Ctx) (o r : Asn) (z : Expr) (v : Value) : Prop where
  goes : ∀ {res}, M.Origin v res → Expr.Ev M x o r z res
  back : M.PlainCasts → ∀ {res}, Expr.Ev M x o r z res → M.Origin v res
  part : partOf z = none
  apart : M.PlainCasts → ∀ p, ¬Apart M z p

theorem exprs_putLast {z : Expr} : ∀ {bs : List Expr} {vs : List Value} {w : Value}, Exprs.Ev M x o r bs (.ok vs) → Expr.Ev M x o r z (.ok w) → Exprs.Ev M x o r (bs ++ [z]) (.ok (vs ++ [w]))
  | [], _, _, .nil, h => .cons h .nil
  | _ :: _, _, _, .cons h1 h2, h => .cons h1 (exprs_putLast h2 h)

theorem exprs_takeLast {z : Expr} : ∀ {bs : List Expr} {us : List Value}, Exprs.Ev M x o r (bs ++ [z]) (.ok us) → ∃ vs w, us = vs ++ [w] ∧ Exprs.Ev M x o r bs (.ok vs) ∧ Expr.Ev M x o r z (.ok w)
  | [], _, .cons h1 .nil => ⟨[], _, rfl, .nil, h1⟩
  | _ :: _, _, .cons h1 h2 => let ⟨_, _, e, h3, h4⟩ := exprs_takeLast h2; ⟨_, _, by rw [e]; rfl, .cons h1 h3, h4⟩

theorem operands_putLast {z : Expr} {w} : ∀ {bs : List Expr} {rs}, Operands.Ev M x o r bs rs → Expr.Ev M x o r z w → Operands.Ev M x o r (bs ++ [z]) (rs ++ [w])
  | [], _, .nil, h => .cons h .nil
  | _ :: _, _, .cons h1 h2, h => .cons h1 (operands_putLast h2 h)

theorem operands_takeLast {z : Expr} : ∀ {bs : List Expr} {us}, Operands.Ev M x o r (bs ++ [z]) us → ∃ rs w, us = rs ++ [w] ∧ Operands.Ev M x o r bs rs ∧ Expr.Ev M x o r z w
  | [], _, .cons h1 .nil => ⟨[], _, rfl, .nil, h1⟩
  | _ :: _, _, .cons h1 h2 => let ⟨_, _, e, h3, h4⟩ := operands_takeLast h2; ⟨_, _, by rw [e]; rfl, .cons h1 h3, h4⟩

/-- `TIMESTAMP_BUCKET` without an origin, and the same call with the origin written in. -/
theorem bucket_onto [hW : M.EngineWhole] {f g : Fn} {v : Value} (hg : f.bucketLong? = some g) (t : Ty) {as bs : List Expr} {z : Expr} (hz : OriginValue M x o' r' z v)
    (h : Each (Onto x (M.under v) o r M o' r') as bs) : Onto x (M.under v) o r M o' r' (.call f t as) (.call g t (bs ++ [z])) := by
  obtain ⟨hon, hf, hl⟩ := bucket_ordinary hg
  have hb := bucket_long hg
  obtain ⟨hv, hp⟩ := into_values h
  obtain ⟨e1, e2⟩ := values_last hz.part bs
  have bad {e : Err} (h2 : M.Origin v (.error e)) : Expr.Ev M x o' r' (.call g t (bs ++ [z])) (.error e) :=
    .callErr hl (by rw [e1]; exact .err (List.mem_append_right _ List.mem_cons_self) (hz.goes h2))
  have ev : ∀ {res}, Expr.Ev (M.under v) x o r (.call f t as) res → Expr.Ev M x o' r' (.call g t (bs ++ [z])) res := by
    intro res h0
    have no {p : Prop} (hn : f.name ∈ lazyNames) : p := absurd hn hf
    cases h0 with
    | call _ h2 h3 =>
      simp only [Meaning.under, hon, ite_true, hg, hb, Option.some.injEq, reduceCtorEq, false_and, exists_false, false_or] at h3
      obtain ⟨_, w, rfl, h4, h5⟩ := h3
      cases w with
      | ok w => exact .call hl (by rw [e1]; exact exprs_putLast (h2.onto hv) (hz.goes h4)) (by rw [e2, ← hp]; exact h5)
      | error e => cases h5; exact bad h4
    | callErr _ h2 =>
      obtain ⟨_, h3, h4⟩ := exprs_error (h2.onto hv)
      exact .callErr hl (by rw [e1]; exact .err (List.mem_append_left _ h3) h4)
    | callForm _ h2 h3 =>
      simp only [Meaning.under, hon, ite_true, hg, hb, Option.some.injEq, reduceCtorEq, false_and, exists_false, false_or] at h3
      obtain ⟨_, w, rfl, h4, h5 | ⟨e, rfl, rfl⟩⟩ := h3
      · exact .callForm hl (by rw [e1]; exact operands_putLast (h2.onto hv) (hz.goes h4)) (by rw [e2, ← hp]; exact h5)
      · exact bad h4
    | conn h1 => exact no (by rcases h1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [show f.name = _ from h] <;> decide)
    | connBad h1 => exact no (by rcases h1 with h | h <;> rw [show f.name = _ from h] <;> decide)
    | ifTrue h1 | ifElse h1 | ifErr h1 | ifBad h1 | caseNo h1 | caseWith h1 | caseErr h1 => exact no (by rw [h1]; decide)
    | first h1 => exact no (by rcases h1 with h | h <;> rw [h] <;> decide)
    | early h1 => exact no h1
  refine ⟨rfl, rfl, ev, ?_⟩
  rintro e ⟨p, h1, h2⟩
  cases h1 with
  | extern h =>
    simp only [Meaning.under, hg, hb, Option.none_or, Option.getD_some] at h
    exact ⟨_, .extern h, ev h2⟩
  | call h3 h4 =>
    obtain ⟨b, hb, hr⟩ := Each.to_mem hv _ h3
    obtain ⟨p', h5, h6⟩ := hr.apart ⟨p, h4, h2⟩
    exact ⟨p', .call (by rw [e1]; exact List.mem_append_left _ hb) h5, h6⟩
  | inside h3 => exact absurd (onZone_engine hon) (by rw [hW.inside f _ h3]; decide)

theorem bucket_from [hW : M.EngineWhole] {f g : Fn} {v : Value} (hM : M.PlainCasts) (hO : M.OriginHolds v) (hg : f.bucketLong? = some g) (t : Ty) {as bs : List Expr} {z : Expr} (hz : OriginValue M x o' r' z v)
    (h : Each (Onto x M o' r' (M.under v) o r) bs as) : Onto x M o' r' (M.under v) o r (.call g t (bs ++ [z])) (.call f t as) := by
  obtain ⟨hon, hf, hl⟩ := bucket_ordinary hg
  have hb := bucket_long hg
  obtain ⟨hv, hp⟩ := into_values h
  obtain ⟨e1, e2⟩ := values_last hz.part bs
  have ev : ∀ {res}, Expr.Ev M x o' r' (.call g t (bs ++ [z])) res → Expr.Ev (M.under v) x o r (.call f t as) res := by
    intro res h0
    have no {p : Prop} (hn : g.name ∈ lazyNames) : p := absurd hn hl
    generalize hc : bs ++ [z] = cs at h0
    cases h0 with
    | call _ h2 h3 =>
      subst hc
      rw [e1] at h2; rw [e2, hp] at h3
      obtain ⟨_, w, rfl, h4, h5⟩ := exprs_takeLast h2
      refine .call hf (h4.onto hv) ?_
      simp only [Meaning.under, hon, ite_true]
      exact .inr ⟨g, .ok w, hg, hz.back hM h5, h3⟩
    | callErr _ h2 =>
      subst hc
      rw [e1] at h2
      obtain ⟨_, h3, h4⟩ := exprs_error h2
      rcases List.mem_append.1 h3 with h3 | h3
      · obtain ⟨b, hb, hr⟩ := Each.to_mem hv _ h3
        exact .callErr hf (.err hb (hr.ev h4))
      · cases List.mem_singleton.1 h3; exact absurd (hz.back hM h4) (hO _)
    | callForm _ h2 h3 =>
      subst hc
      rw [e1] at h2; rw [e2, hp] at h3
      obtain ⟨_, w, rfl, h4, h5⟩ := operands_takeLast h2
      refine .callForm hf (h4.onto hv) ?_
      simp only [Meaning.under, hon, ite_true]
      exact .inr ⟨g, w, hg, hz.back hM h5, .inl h3⟩
    | conn h1 => exact no (by rcases h1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [show g.name = _ from h] <;> decide)
    | connBad h1 => exact no (by rcases h1 with h | h <;> rw [show g.name = _ from h] <;> decide)
    | ifTrue h1 | ifElse h1 | ifErr h1 | ifBad h1 | caseNo h1 | caseWith h1 | caseErr h1 => exact no (by rw [h1]; decide)
    | first h1 => exact no (by rcases h1 with h | h <;> rw [h] <;> decide)
    | early h1 => exact no h1
  refine ⟨rfl, rfl, ev, ?_⟩
  rintro e ⟨p, h1, h2⟩
  cases h1 with
  | extern h => exact ⟨_, .extern (by simpa only [Meaning.under, hg, hb, Option.none_or, Option.getD_some] using h), ev h2⟩
  | call h3 h4 =>
    rw [e1, List.mem_append, List.mem_singleton] at h3
    rcases h3 with h3 | rfl
    · obtain ⟨b, hb, hr⟩ := Each.to_mem hv _ h3
      obtain ⟨p', h5, h6⟩ := hr.apart ⟨p, h4, h2⟩
      exact ⟨p', .call hb h5, h6⟩
    · exact absurd h4 (hz.apart hM p)
  | inside h3 => exact absurd (bucket_engine hg) (by rw [hW.inside g _ h3]; decide)

/-- The origin as it is written in: the text, read in the zone. -/
theorem ZoneValue.origin [hW : M.EngineWhole] {z : Expr} {v : Value} (hz : ZoneValue M x o r z v) (l : Bool) (i : Int) :
    OriginValue M x o r (.call (zoneCast zonedText textTy (.simple "TIMESTAMP") false) (.simple "TIMESTAMP") [.lit textTy (.string originText) l i, z]) v := by
  have hl : (zoneCast zonedText textTy (.simple "TIMESTAMP") false).name ∉ lazyNames := by decide
  have e1 : valueArgs [.lit textTy (.string originText) l i, z] = [.lit textTy (.string originText) l i, z] := by
    simp only [valueArgs, List.filter_cons, hz.part]; rfl
  have e2 : [Expr.lit textTy (.string originText) l i, z].filterMap partOf = [] := by simp only [List.filterMap_cons, hz.part]; rfl
  refine ⟨fun h => ?_, fun hM _ hv => ?_, rfl, fun hM p h1 => ?_⟩
  · exact .call hl (by rw [e1]; exact .cons (.lit rfl) (.cons ((hz.ev _).2 rfl) .nil)) (by rw [e2]; exact h)
  · obtain ⟨hform, -⟩ := hM (zoneCast zonedText textTy (.simple "TIMESTAMP") false) (by simp [zoneCast])
    have no {p : Prop} (hn : (zoneCast zonedText textTy (.simple "TIMESTAMP") false).name ∈ lazyNames) : p := absurd hn hl
    generalize hcs : [Expr.lit textTy (.string originText) l i, z] = cs at hv
    cases hv with
    | call _ h2 h3 =>
      subst hcs
      rw [e1] at h2; rw [e2] at h3
      cases h2 with
      | cons h4 h5 => cases h5 with
        | cons h6 h7 => cases h7; cases (hz.ev _).1 h6; cases h4 with | lit h4 => cases h4; exact h3
    | callErr _ h2 =>
      subst hcs
      rw [e1] at h2
      cases h2 with
      | err h4 h5 =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl
        · cases h5
        · cases (hz.ev _).1 h5
    | callForm _ _ h3 => exact absurd h3 (hform _ _ _)
    | conn h1 => exact no (by rcases h1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [show (zoneCast zonedText textTy (.simple "TIMESTAMP") false).name = _ from h] <;> decide)
    | connBad h1 => exact no (by rcases h1 with h | h <;> rw [show (zoneCast zonedText textTy (.simple "TIMESTAMP") false).name = _ from h] <;> decide)
    | ifTrue h1 | ifElse h1 | ifErr h1 | ifBad h1 | caseNo h1 | caseWith h1 | caseErr h1 => exact no (by rw [h1]; decide)
    | first h1 => exact no (by rcases h1 with h | h <;> rw [h] <;> decide)
    | early h1 => exact no h1
  · cases h1 with
    | extern h => exact absurd h (hM _ (by simp [zoneCast])).2
    | call h3 h4 =>
      rw [e1] at h3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl
      · cases h4
      · exact absurd h4 (hz.apart p)
    | inside h3 => exact absurd (hW.inside _ _ h3) (by decide)

/-- A cast that names no zone, and the function with the zone written in. -/
theorem zoneCast_onto {n : String} {v : Value} {t : Ty} {a b z : Expr} (hc : castOnZone a.type t = true) (hn : castZone a.type t = some n) (s : Bool) (hz : ZoneValue M x o' r' z v)
    (hp : partOf a = none) (h : Onto x (M.under v) o r M o' r' a b) : Onto x (M.under v) o r M o' r' (.cast t a s) (.call (zoneCast n a.type t s) t [b, z]) := by
  have hl : (zoneCast n a.type t s).name ∉ lazyNames := (castZone_ordinary hn).1
  have e1 : valueArgs [b, z] = [b, z] := by simp [valueArgs, ← h.part, hp, hz.part]
  have e2 : [b, z].filterMap partOf = [] := by simp [← h.part, hp, hz.part]
  refine ⟨rfl, rfl, fun hv => ?_, ?_⟩
  · cases hv with
    | cast h1 h2 =>
      simp only [Meaning.under, hc, ite_true, hn, Option.some.injEq, exists_eq_left'] at h2
      exact .call hl (by rw [e1]; exact .cons (h.ev h1) (.cons ((hz.ev _).2 rfl) .nil)) (by rw [e2]; exact h2)
    | castErr h1 => exact .callErr hl (by rw [e1]; exact .err List.mem_cons_self (h.ev h1))
  · rintro e ⟨p, h1, h2⟩
    cases h1 with
    | cast h1 => obtain ⟨p', h5, h6⟩ := h.apart ⟨p, h1, h2⟩; exact ⟨p', .call (by rw [e1]; exact List.mem_cons_self) h5, h6⟩

theorem zoneCast_from [hW : M.EngineWhole] {n : String} {v : Value} {t : Ty} {a b z : Expr} (hM : M.PlainCasts) (hc : castOnZone a.type t = true) (hn : castZone a.type t = some n) (s : Bool)
    (hz : ZoneValue M x o' r' z v) (hp : partOf a = none) (h : Onto x M o' r' (M.under v) o r b a) :
    Onto x M o' r' (M.under v) o r (.call (zoneCast n a.type t s) t [b, z]) (.cast t a s) := by
  obtain ⟨hl, hm⟩ := castZone_ordinary hn
  obtain ⟨hform, hapart⟩ := hM (zoneCast n a.type t s) hm
  have no {p : Prop} (hn : (zoneCast n a.type t s).name ∈ lazyNames) : p := absurd hn hl
  have e1 : valueArgs [b, z] = [b, z] := by simp [valueArgs, h.part, hp, hz.part]
  have e2 : [b, z].filterMap partOf = [] := by simp [h.part, hp, hz.part]
  refine ⟨rfl, rfl, fun hv => ?_, ?_⟩
  · generalize hcs : [b, z] = cs at hv
    cases hv with
    | call _ h2 h3 =>
      subst hcs
      rw [e1] at h2; rw [e2] at h3
      cases h2 with
      | cons h4 h5 => cases h5 with
        | cons h6 h7 =>
          cases h7; cases (hz.ev _).1 h6
          exact .cast (h.ev h4) (by simpa only [Meaning.under, hc, ite_true, hn, Option.some.injEq, exists_eq_left'] using h3)
    | callErr _ h2 =>
      subst hcs
      rw [e1] at h2
      cases h2 with
      | err h4 h5 =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl
        · exact .castErr (h.ev h5)
        · cases (hz.ev _).1 h5
    | callForm _ _ h3 => exact absurd h3 (hform _ _ _)
    | conn h1 => exact no (by rcases h1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [show (zoneCast n a.type t s).name = _ from h] <;> decide)
    | connBad h1 => exact no (by rcases h1 with h | h <;> rw [show (zoneCast n a.type t s).name = _ from h] <;> decide)
    | ifTrue h1 | ifElse h1 | ifErr h1 | ifBad h1 | caseNo h1 | caseWith h1 | caseErr h1 => exact no (by rw [h1]; decide)
    | first h1 => exact no (by rcases h1 with h | h <;> rw [h] <;> decide)
    | early h1 => exact no h1
  · rintro e ⟨p, h1, h2⟩
    cases h1 with
    | extern h => exact absurd h hapart
    | call h3 h4 =>
      rw [e1] at h3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl
      · obtain ⟨p', h5, h6⟩ := h.apart ⟨p, h4, h2⟩; exact ⟨p', .cast h5, h6⟩
      · exact absurd h4 (hz.apart p)
    | inside h3 =>
      have : ∀ m ∈ ["GoogleSQL:date", "GoogleSQL:datetime", "GoogleSQL:time", "GoogleSQL:string", "GoogleSQL:timestamp", zonedText], "GoogleSQL:".toList.isPrefixOf m.toList = true := by decide
      exact absurd (this _ hm) (by rw [show "GoogleSQL:".toList.isPrefixOf n.toList = false from hW.inside _ _ h3]; decide)

/-! ## The comparison -/

/-- 意味: 式の中のいまの所で、既定のタイムゾーンをどう読むか。定数か、列か（`true` は、外側の問い合わせの列）。「なし」は、読めないこと。 -/
inductive ZoneAt where
  | text (s : String)
  | read (outer : Bool)
  | absent

/-- 意味: 式が、いまの所でのタイムゾーンの読み方のとおりの式であること。`zc` は、タイムゾーンの列。 -/
def ZoneAt.is (zc : Col) : ZoneAt → Expr → Bool
  | .text s, .lit t l _ _ => decide (t = zc.type) && Lit.same 1 l (.string s)
  | .read k, .col c b => decide (c = zc) && k == b
  | _, _ => false

/-- 意味: 式が、いまの所でのタイムゾーンで読んだ 1950-01-01 00:00:00 であること。 -/
def ZoneAt.isOrigin (zc : Col) (a : ZoneAt) : Expr → Bool
  | .call f t [.lit u l _ _, z] => decide (f = zoneCast zonedText textTy (.simple "TIMESTAMP") false) && decide (t = .simple "TIMESTAMP") && decide (u = textTy) &&
      Lit.same 1 l (.string originText) && a.is zc z
  | _ => false

/-- 意味: 列 `ps` を受け取る副問い合わせの中での、タイムゾーンの読み方。 -/
def ZoneAt.inner (zc : Col) (ps : List (Col × Bool)) : ZoneAt → ZoneAt
  | .text s => .text s
  | _ => if ps.any (fun p => decide (p.1.id = zc.id)) then .read true else .absent

/-- 意味: 副問い合わせに渡す列 `ps` と `qs` が、タイムゾーンの列のほかは同じであること。 -/
def handedAlike (zc : Col) (a b : ZoneAt) (ps qs : List (Col × Bool)) : Bool :=
  decide (ps.map (·.1.id)).Nodup && decide (qs.map (·.1.id)).Nodup &&
    decide (ps.filter (fun p => p.1.id ≠ zc.id) = qs.filter fun p => p.1.id ≠ zc.id) &&
    ps.all (fun p => decide (p.1.id ≠ zc.id) || a.is zc (.col p.1 p.2)) && qs.all fun p => decide (p.1.id ≠ zc.id) || b.is zc (.col p.1 p.2)

/-- 意味: `bs` が、`as` と `f` で比べて同じ式の並びと、`last` に当たる最後の 1 つであること。 -/
def sameButLast (f : Expr → Expr → Bool) (last : Expr → Bool) : List Expr → List Expr → Bool
  | [], [z] => last z
  | a :: as, b :: bs => f a b && sameButLast f last as bs
  | _, _ => false

mutual
/-- **The body with the zone written in, against the body as it was written.** `a` and `b` say how the zone is read at this place in each of them.

意味: 式 `f` が、式 `e` の、タイムゾーンを書いていない呼び出しと型の変換のすべてに、タイムゾーンを書き入れたものであることの検査。既定のタイムゾーンによりうるのに
書き入れる形の無いものがあれば、通らない。起点を省いた `TIMESTAMP_BUCKET` に起点を書き入れたものは、`k` のときだけ通る。問い合わせのうちで中を調べるのは、`WITH` を書き直した、1 行の上の計算だけである。 -/
def Expr.zonedB (k : Bool) (zc : Col) : Nat → ZoneAt → ZoneAt → Expr → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, _, _, .lit t l e i, f => Expr.same (n + 1) (.lit t l e i) f
  | n + 1, a, b, .col c l, f => if c.id = zc.id then a.is zc (.col c l) && b.is zc f else Expr.same (n + 1) (.col c l) f
  | n + 1, a, b, .call f t as, .call g u bs => decide (t = u) &&
      if f.onZone then decide (f.long? = some g) && sameButLast (Expr.zonedB k zc n a b) (b.is zc) as bs ||
        k && decide (f.bucketLong? = some g) && sameButLast (Expr.zonedB k zc n a b) (b.isOrigin zc) as bs
      else decide (f = g) && sameAll (Expr.zonedB k zc n a b) as bs
  | n + 1, a, b, .cast t e s, .cast u f q => decide (t = u) && s == q && !castOnZone e.type t && Expr.zonedB k zc n a b e f
  | n + 1, a, b, .cast t e s, .call g u [f, z] => decide (t = u) && castOnZone e.type t && (partOf e).isNone &&
      (castZone e.type t).any (fun m => decide (g = zoneCast m e.type t s)) && Expr.zonedB k zc n a b e f && b.is zc z
  | n + 1, a, b, .makeStruct t as, .makeStruct u bs => decide (t = u) && sameAll (Expr.zonedB k zc n a b) as bs
  | n + 1, a, b, .getField t e i, .getField u f j => decide (t = u) && decide (i = j) && Expr.zonedB k zc n a b e f
  | n + 1, a, b, .withExpr t _ _ e, .withExpr u _ _ f => decide (t = u) && Expr.zonedB k zc n a b e f
  | n + 1, a, b, .subquery t l ps none s, .subquery u m qs none q =>
      decide (t = u) && l == m && handedAlike zc a b ps qs && Scan.zonedB k zc n (a.inner zc ps) (b.inner zc qs) s q
  | _ + 1, _, _, _, _ => false
/-- 意味: 1 行の上の計算についての、同じ検査。 -/
def Scan.zonedB (k : Bool) (zc : Col) : Nat → ZoneAt → ZoneAt → Scan → Scan → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, _, .singleRow h, .singleRow g => decide (h = g)
  | n + 1, a, b, .project h cs i, .project g ds j =>
      decide (h = g) && sameAll (fun c d => decide (c.1 = d.1) && Expr.zonedB k zc n a b c.2 d.2) cs ds && Scan.zonedB k zc n a b i j
  | _ + 1, _, _, _, _ => false
end

/-- 意味: 行の下で、タイムゾーンの読み方のとおりに読むと、値 `v` になること。 -/
def ZoneAt.Holds (zc : Col) (v : Value) (o r : Asn) : ZoneAt → Prop
  | .text s => v = some (.str s)
  | .read k => (if k then o else r) zc.id = some v
  | .absent => True

/-- 意味: 2 つの行の組が、タイムゾーンの列のほかは同じで、それぞれの読み方でタイムゾーンが `v` であること。 -/
structure ZoneRows (zc : Col) (v : Value) (a b : ZoneAt) (o r o' r' : Asn) : Prop where
  outer : ∀ i, i ≠ zc.id → o' i = o i
  row : ∀ i, i ≠ zc.id → r' i = r i
  left : a.Holds zc v o r
  right : b.Holds zc v o' r'

theorem ZoneAt.settled {zc : Col} {v : Value} {a : ZoneAt} {e : Expr} (h : a.is zc e = true) (hv : a.Holds zc v o r) (M : Meaning) (x : Ctx) :
    ZoneValue M x o r e v ∧ e.type = zc.type := by
  unfold ZoneAt.is at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    rw [Lit.same_eq _ _ _ h2]
    refine ⟨⟨fun res => ⟨fun h => ?_, fun h => ?_⟩, rfl, fun p h => by cases h⟩, h1⟩
    · cases h with | lit h => rw [show v = _ from hv]; cases h; rfl
    · subst h; exact .lit (by rw [show v = _ from hv]; rfl)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨fun res => ⟨fun h => ?_, fun h => ?_⟩, rfl, fun p h => by cases h⟩, rfl⟩
    · cases h with
      | col h => rw [show r _ = _ from hv] at h; cases h; rfl
      | outer h => rw [show o _ = _ from hv] at h; cases h; rfl
    · subst h
      rename_i k _
      cases k
      · exact .col hv
      · exact .outer hv
  · cases h

theorem ZoneAt.origin {zc : Col} {v : Value} {a : ZoneAt} {e : Expr} (h : a.isOrigin zc e = true) (hv : a.Holds zc v o r) (M : Meaning) [M.EngineWhole] (x : Ctx) : OriginValue M x o r e v := by
  unfold ZoneAt.isOrigin at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h1⟩, h2⟩ := h
    rw [Lit.same_eq _ _ _ h1]
    exact (ZoneAt.settled h2 hv M x).1.origin _ _
  · cases h

theorem ZoneValue.onto {v : Value} {a b : Expr} (ha : ZoneValue M x o r a v) (hb : ZoneValue M' x o' r' b v) (ht : a.type = b.type) : Onto x M o r M' o' r' a b :=
  ⟨ht, ha.part.trans hb.part.symm, fun h => (hb.ev _).2 ((ha.ev _).1 h), fun ⟨p, h, _⟩ => absurd h (ha.apart p)⟩

/-- What a subquery receives. -/
theorem ZoneRows.handed {zc : Col} {v : Value} {a b : ZoneAt} {ps qs : List (Col × Bool)} {p : Asn} (h : ZoneRows zc v a b o r o' r') (hq : handedAlike zc a b ps qs = true)
    (hp : Params o r ps p) : ∃ p', Params o' r' qs p' ∧ ∀ q, ZoneRows zc v (a.inner zc ps) (b.inner zc qs) p q p' q := by
  simp only [handedAlike, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hq
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hq
  have both {c : Col × Bool} (hc : c.1.id ≠ zc.id) : c ∈ ps ↔ c ∈ qs := by
    have := congrArg (c ∈ ·) h3
    simpa [List.mem_filter, hc] using this
  have same {c : Col × Bool} (hc : c.1.id ≠ zc.id) : readFrom o' r' c = readFrom o r c := by
    unfold readFrom; split
    · exact h.outer _ hc
    · exact h.row _ hc
  have zone {a : ZoneAt} {o r : Asn} {c : Col × Bool} (hc : c.1.id = zc.id) (ha : c.1.id ≠ zc.id ∨ a.is zc (.col c.1 c.2) = true) (hv : a.Holds zc v o r) :
      readFrom o r c = some v := by
    have ha := ha.resolve_left (fun h => h hc)
    cases a with
    | read k =>
      simp only [ZoneAt.is, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
      unfold readFrom
      rw [← ha.2, ha.1]
      cases k <;> exact hv
    | _ => cases ha
  obtain ⟨p', h6, h7, h8⟩ := params_exist (o := o') (r := r') qs (fun d hd => by
    by_cases hc : d.1.id = zc.id
    · rw [zone hc (h5 d hd) h.right]; rfl
    · obtain ⟨u, -, h9⟩ := params_value hp h1 d ((both hc).2 hd)
      rw [same hc, h9]; rfl) fun c hc d hd e => by rw [nodup_inj h2 hc hd e]
  have holds {a : ZoneAt} {o r : Asn} {ps : List (Col × Bool)} {p : Asn} (hv : a.Holds zc v o r) (hr : ∀ c ∈ ps, c.1.id ≠ zc.id ∨ a.is zc (.col c.1 c.2) = true)
      (hp : ∀ c ∈ ps, p c.1.id = readFrom o r c) (q : Asn) : (a.inner zc ps).Holds zc v p q := by
    cases a with
    | text s => exact hv
    | _ =>
      all_goals
        simp only [ZoneAt.inner]
        split
        · rename_i h9
          obtain ⟨c, hc, h9⟩ := List.any_eq_true.1 h9
          rw [decide_eq_true_eq] at h9
          show p zc.id = some v
          rw [← h9, hp c hc, zone h9 (hr c hc) hv]
        · trivial
  have hp' : ∀ c ∈ ps, p c.1.id = readFrom o r c := fun c hc => by obtain ⟨u, h9, h10⟩ := params_value hp h1 c hc; rw [h9, h10]
  refine ⟨p', h6, fun q => ⟨fun i hi => ?_, fun _ _ => rfl, holds h.left h4 hp' q, holds h.right h5 h7 q⟩⟩
  by_cases hm : i ∈ qs.map (·.1.id)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
    rw [h7 c hc, hp' c ((both hi).2 hc), same hi]
  · rw [h8 i hm]
    obtain ⟨vs, -, rfl⟩ := hp
    refine (Asn.of_none _ vs fun hm' => ?_).symm
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm'
    exact hm (List.mem_map_of_mem ((both hi).1 hc))

theorem handedAlike_symm {zc : Col} {a b : ZoneAt} {ps qs : List (Col × Bool)} (h : handedAlike zc a b ps qs = true) : handedAlike zc b a qs ps = true := by
  simp only [handedAlike, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.2, h.1.1.1.1⟩, h.1.1.2.symm⟩, h.2⟩, h.1.2⟩

theorem sameButLast_split {f : Expr → Expr → Bool} {l : Expr → Bool} : ∀ {as bs : List Expr}, sameButLast f l as bs = true →
    ∃ cs z, bs = cs ++ [z] ∧ sameAll f as cs = true ∧ l z = true
  | [], [z], h => ⟨[], z, rfl, rfl, h⟩
  | a :: as, b :: bs, h => by
    simp only [sameButLast, Bool.and_eq_true] at h
    obtain ⟨cs, z, rfl, h1, h2⟩ := sameButLast_split h.2
    exact ⟨b :: cs, z, rfl, by simp only [sameAll, h.1, h1, Bool.and_self], h2⟩
  | [], [], h | [], _ :: _ :: _, h | _ :: _, [], h => by simp [sameButLast] at h

/-- 意味: 式 `e` に、起点を省いた `TIMESTAMP_BUCKET` の、既定のタイムゾーンで起点を読む呼び出しが、どこにも無いこと。 -/
def Expr.noOrigin (e : Expr) : Bool := e.calls fun f _ => f.bucketLong?.isNone

theorem sameAll_narrow {α : Type} {p q : α → α → Bool} : ∀ {as bs : List α}, (∀ a ∈ as, ∀ b, p a b = true → q a b = true) → sameAll p as bs = true → sameAll q as bs = true
  | [], [], _, h => h
  | a :: as, b :: bs, hp, h => by
    simp only [sameAll, Bool.and_eq_true] at h ⊢
    exact ⟨hp a (.head _) b h.1, sameAll_narrow (fun x hx => hp x (.tail _ hx)) h.2⟩
  | [], _ :: _, _, h => h
  | _ :: _, [], _, h => h

theorem sameButLast_narrow {p q : Expr → Expr → Bool} {last : Expr → Bool} : ∀ {as bs : List Expr}, (∀ a ∈ as, ∀ b, p a b = true → q a b = true) →
    sameButLast p last as bs = true → sameButLast q last as bs = true
  | [], [], _, h | [], [_], _, h | [], _ :: _ :: _, _, h | _ :: _, [], _, h => h
  | a :: as, b :: bs, hp, h => by
    simp only [sameButLast, Bool.and_eq_true] at h ⊢
    exact ⟨hp a (.head _) b h.1, sameButLast_narrow (fun x hx => hp x (.tail _ hx)) h.2⟩

/-- A body without such a bucket passes the comparison also where no origin may be written in. -/
theorem zonedB_without {zc : Col} : ∀ n : Nat,
    (∀ {a b : ZoneAt} {e f : Expr}, e.noOrigin = true → Expr.zonedB true zc n a b e f = true → Expr.zonedB false zc n a b e f = true) ∧
    ∀ {a b : ZoneAt} {s t : Scan}, s.calls (fun f _ => f.bucketLong?.isNone) = true → Scan.zonedB true zc n a b s t = true → Scan.zonedB false zc n a b s t = true
  | 0 => ⟨fun _ h => by simp [Expr.zonedB] at h, fun _ h => by simp [Scan.zonedB] at h⟩
  | n + 1 => by
    obtain ⟨ihe, ihs⟩ := zonedB_without (zc := zc) n
    refine ⟨fun {a b e f} hc h => ?_, fun {a b s t} hc h => ?_⟩
    · unfold Expr.noOrigin at hc
      match e, f with
      | .lit .., _ => simpa only [Expr.zonedB] using h
      | .col .., _ => simpa only [Expr.zonedB] using h
      | .call f _ as, .call g _ bs =>
        simp only [Expr.calls, Bool.and_eq_true, Expr.allCalls_iff] at hc
        simp only [Expr.zonedB, Bool.and_eq_true] at h ⊢
        refine ⟨h.1, ?_⟩
        have h := h.2
        split at h <;> rename_i ho
        · rw [ite_eq_left ho]
          have hn : f.bucketLong? = none := by simpa using hc.1
          simp only [hn, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, or_false] at h ⊢
          exact ⟨h.1, sameButLast_narrow (fun x hx _ => ihe (hc.2 x hx)) h.2⟩
        · rw [ite_eq_right ho]
          rw [Bool.and_eq_true] at h ⊢
          exact ⟨h.1, sameAll_narrow (fun x hx _ => ihe (hc.2 x hx)) h.2⟩
      | .cast .., .cast .. =>
        simp only [Expr.zonedB, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ihe hc h.2⟩
      | .cast .., .call _ _ [_, _] =>
        simp only [Expr.zonedB, Bool.and_eq_true] at h ⊢
        exact ⟨⟨h.1.1, ihe hc h.1.2⟩, h.2⟩
      | .makeStruct _ as, .makeStruct .. =>
        simp only [Expr.calls, Expr.allCalls_iff] at hc
        simp only [Expr.zonedB, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, sameAll_narrow (fun x hx _ => ihe (hc x hx)) h.2⟩
      | .getField .., .getField .. =>
        simp only [Expr.zonedB, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ihe hc h.2⟩
      | .withExpr .., .withExpr .. =>
        simp only [Expr.calls, Bool.and_eq_true] at hc
        simp only [Expr.zonedB, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ihe hc.2 h.2⟩
      | .subquery _ _ _ none _, .subquery _ _ _ none _ =>
        simp only [Expr.zonedB, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ihs hc h.2⟩
    · match s, t with
      | .singleRow _, .singleRow _ => simpa only [Scan.zonedB] using h
      | .project _ cs i, .project .. =>
        simp only [Scan.calls, Bool.and_eq_true, Expr.columnCalls_iff] at hc
        simp only [Scan.zonedB, Bool.and_eq_true] at h ⊢
        refine ⟨⟨h.1.1, sameAll_narrow (fun x hx y hy => ?_) h.1.2⟩, ihs hc.2 h.2⟩
        rw [Bool.and_eq_true] at hy ⊢
        exact ⟨hy.1, ihe (hc.1 _ (List.mem_map_of_mem hx)) hy.2⟩

theorem Scan.zonedB_head {k : Bool} {zc : Col} {n : Nat} {a b : ZoneAt} {s t : Scan} (h : Scan.zonedB k zc n a b s t = true) : s.head = t.head := by
  unfold Scan.zonedB at h
  split at h
  · contradiction
  · simpa [Scan.head] using h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
  · cases h

theorem under_plain {f : Fn} {v : Value} (h : f.onZone = false) : (M.under v).scalar f = M.scalar f ∧ (M.under v).form f = M.form f ∧ (M.under v).apart f = M.apart f := by
  refine ⟨?_, ?_, ?_⟩
  · funext ps t vs res; simp only [Meaning.under, h, Bool.false_eq_true, ite_false]
  · funext ps rs res; simp only [Meaning.under, h, Bool.false_eq_true, ite_false]
  · simp only [Meaning.under, Fn.long?, Fn.bucketLong?, h, Bool.false_and, Bool.false_eq_true, ite_false, Option.or_none, Option.getD_none]

theorem each_and {α β : Type} {R : α → β → Prop} {S : β → α → Prop} {p : Prop} : ∀ {l : List α} {m : List β}, Each (fun a b => R a b ∧ (p → S b a)) l m → Each R l m ∧ (p → Each S m l)
  | [], [], _ => ⟨trivial, fun _ => trivial⟩
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨⟨h.1, (each_and hs).1⟩, fun hp => ⟨h.2 hp, (each_and hs).2 hp⟩⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem columns_both {R : Expr → Expr → Prop} : ∀ {cs ds : List (Col × Expr)}, Each (fun c d : Col × Expr => c.1 = d.1 ∧ R c.2 d.2) cs ds →
    cs.map (·.1.id) = ds.map (·.1.id) ∧ Each R (cs.map (·.2)) (ds.map (·.2))
  | [], [], _ => ⟨rfl, trivial⟩
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨by simp only [List.map_cons, h.1, (columns_both hs).1], ⟨h.2, (columns_both hs).2⟩⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem zonedB_both [M.EngineWhole] {k : Bool} {zc : Col} {v : Value} : ∀ n : Nat,
    (∀ {a b : ZoneAt} {o r o' r' : Asn} (e f : Expr), ZoneRows zc v a b o r o' r' → Expr.zonedB k zc n a b e f = true →
      Onto x (M.under v) o r M o' r' e f ∧ (M.PlainCasts ∧ (k = true → M.OriginHolds v) → Onto x M o' r' (M.under v) o r f e)) ∧
    ∀ {a b : ZoneAt} {p p' : Asn} (s t : Scan), (∀ q, ZoneRows zc v a b p q p' q) → Scan.zonedB k zc n a b s t = true →
      (∀ res, Scan.Ev (M.under v) x p s res → Scan.Ev M x p' t res) ∧ (M.PlainCasts ∧ (k = true → M.OriginHolds v) → ∀ res, Scan.Ev M x p' t res → Scan.Ev (M.under v) x p s res)
  | 0 => ⟨fun _ _ _ h => by simp [Expr.zonedB] at h, fun _ _ _ h => by simp [Scan.zonedB] at h⟩
  | n + 1 => by
    have ih := zonedB_both (k := k) (zc := zc) (v := v) n
    constructor
    · intro a b o r o' r' e f hr h
      unfold Expr.zonedB at h
      split at h
      all_goals try cases ‹n + 1 = _ + 1›
      · contradiction
      · rw [← Expr.same_eq _ _ _ h]; exact ⟨lit_onto .., fun _ => lit_onto ..⟩
      · split at h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨h1, h3⟩ := ZoneAt.settled h.1 hr.left (M.under v) x
          obtain ⟨h2, h4⟩ := ZoneAt.settled h.2 hr.right M x
          exact ⟨h1.onto h2 (h3.trans h4.symm), fun _ => h2.onto h1 (h4.trans h3.symm)⟩
        · rename_i c k hc
          rw [← Expr.same_eq _ _ _ h]
          have h1 : ∀ {res}, Expr.Ev (M.under v) x o r (.col c k) res ↔ Expr.Ev M x o' r' (.col c k) res := by
            intro res
            constructor <;> intro h9 <;> cases h9 with
            | col h8 => exact .col (by first | exact (hr.row _ hc).trans h8 | exact (hr.row _ hc).symm.trans h8)
            | outer h8 => exact .outer (by first | exact (hr.outer _ hc).trans h8 | exact (hr.outer _ hc).symm.trans h8)
          exact ⟨⟨rfl, rfl, h1.1, fun ⟨_, h, _⟩ => by cases h⟩, fun _ => ⟨rfl, rfl, h1.2, fun ⟨_, h, _⟩ => by cases h⟩⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        split at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with ⟨h1, h2⟩ | ⟨⟨hk, h1⟩, h2⟩
          · obtain ⟨cs, z, rfl, h3, h4⟩ := sameButLast_split h2
            obtain ⟨h5, h6⟩ := each_and (sameAll_each (fun e f => ih.1 e f hr) _ _ h3)
            have h7 := (ZoneAt.settled h4 hr.right M x).1
            exact ⟨long_onto h1 _ h7 h5, fun hM => long_from h1 _ h7 (h6 hM)⟩
          · obtain ⟨cs, z, rfl, h3, h4⟩ := sameButLast_split h2
            obtain ⟨h5, h6⟩ := each_and (sameAll_each (fun e f => ih.1 e f hr) _ _ h3)
            have h7 := ZoneAt.origin h4 hr.right M x
            exact ⟨bucket_onto h1 _ h7 h5, fun hM => bucket_from hM.1 (hM.2 hk) h1 _ h7 (h6 hM)⟩
        · rename_i hz
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨rfl, h⟩ := h
          obtain ⟨h5, h6⟩ := each_and (sameAll_each (fun e f => ih.1 e f hr) _ _ h)
          obtain ⟨k1, k2, k3⟩ := under_plain (M := M) (v := v) (Bool.not_eq_true _ ▸ hz)
          obtain ⟨j1, j2, -⟩ := under_plain (M := M) (v := v) (inside_offZone _)
          exact ⟨call_onto _ (by rw [k1]; exact fun _ _ _ h => h) (by rw [k2]; exact fun _ _ _ h => h) (by rw [k3]; exact id) (by rw [j1, j2]; exact fun _ h => ⟨h, fun _ _ _ h => h, fun _ _ _ h => h⟩) h5,
            fun hM => call_onto _ (by rw [k1]; exact fun _ _ _ h => h) (by rw [k2]; exact fun _ _ _ h => h) (by rw [k3]; exact id) (by rw [j1, j2]; exact fun _ h => ⟨h, fun _ _ _ h => h, fun _ _ _ h => h⟩) (h6 hM)⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h⟩ := h
        obtain ⟨h5, h6⟩ := ih.1 _ _ hr h
        exact ⟨cast_onto _ _ (by simp only [Meaning.under, h1, Bool.false_eq_true, ite_false]; exact fun _ _ h => h) h5,
          fun hM => cast_onto _ _ (by rw [← h5.type]; simp only [Meaning.under, h1, Bool.false_eq_true, ite_false]; exact fun _ _ h => h) (h6 hM)⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, Option.any_eq_true] at h
        obtain ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, m, h3, rfl⟩, h4⟩, h5⟩ := h
        obtain ⟨h6, h7⟩ := ih.1 _ _ hr h4
        have h8 := (ZoneAt.settled h5 hr.right M x).1
        exact ⟨zoneCast_onto h1 h3 _ h8 h2 h6, fun hM => zoneCast_from hM.1 h1 h3 _ h8 h2 (h7 hM)⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨h5, h6⟩ := each_and (sameAll_each (fun e f => ih.1 e f hr) _ _ h)
        exact ⟨makeStruct_onto _ h5, fun hM => makeStruct_onto _ (h6 hM)⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h
        obtain ⟨h5, h6⟩ := ih.1 _ _ hr h
        exact ⟨getField_onto _ _ h5, fun hM => getField_onto _ _ (h6 hM)⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨h5, h6⟩ := ih.1 _ _ hr h
        exact ⟨withExpr_onto _ _ _ _ _ h5, fun hM => withExpr_onto _ _ _ _ _ (h6 hM)⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
        have hh := Scan.zonedB_head h2
        refine ⟨subquery_onto' _ _ hh fun p hp => ?_, fun hM => subquery_onto' _ _ hh.symm fun p hp => ?_⟩
        · obtain ⟨p', h3, h4⟩ := hr.handed h1 hp
          exact ⟨p', h3, (ih.2 _ _ h4 h2).1⟩
        · have h1' := handedAlike_symm h1
          have hr' : ZoneRows zc v _ _ o' r' o r := ⟨fun i hi => (hr.outer i hi).symm, fun i hi => (hr.row i hi).symm, hr.right, hr.left⟩
          obtain ⟨p', h3, h4⟩ := hr'.handed h1' hp
          exact ⟨p', h3, (ih.2 _ _ (fun q => ⟨fun i hi => ((h4 q).outer i hi).symm, fun _ _ => rfl, (h4 q).right, (h4 q).left⟩) h2).2 hM⟩
      · cases h
    · intro a b p p' s t hr h
      unfold Scan.zonedB at h
      split at h
      all_goals try cases ‹n + 1 = _ + 1›
      · contradiction
      · simp only [decide_eq_true_eq] at h
        subst h
        refine ⟨fun res h1 => ?_, fun _ res h1 => ?_⟩ <;> cases h1 with
          | singleRow => exact .singleRow
          | input hm _ => simp [Scan.inputs] at hm
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, h1⟩, h2⟩ := h
        rename_i cs i ds j
        obtain ⟨h3, h3'⟩ := ih.2 _ _ hr h2
        have h4 : ∀ q, cs.map (·.1.id) = ds.map (·.1.id) ∧
            Each (fun e f => Onto x (M.under v) p q M p' q e f ∧ (M.PlainCasts ∧ (k = true → M.OriginHolds v) → Onto x M p' q (M.under v) p q f e)) (cs.map (·.2)) (ds.map (·.2)) :=
          fun q => columns_both (R := fun e f => Onto x (M.under v) p q M p' q e f ∧ (M.PlainCasts ∧ (k = true → M.OriginHolds v) → Onto x M p' q (M.under v) p q f e))
            (sameAll_each (fun c d h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1, ih.1 _ _ (hr q) h.2⟩) _ _ h1)
        have h5 := (h4 .empty).1
        have h6 := fun q => each_and (h4 q).2
        refine ⟨fun res h7 => ?_, fun hM res h7 => ?_⟩
        · cases h7 with
          | project h8 h9 h10 => exact .project (h3 _ h8) (computed_onto h5 (fun q => (h6 q).1) h9) h10
          | projectErr h8 h9 => exact .projectErr (h3 _ h8) (computed_onto h5 (fun q => (h6 q).1) h9)
          | input hm h8 =>
            simp only [Scan.inputs, List.mem_singleton] at hm
            subst hm; exact .input List.mem_cons_self (h3 _ h8)
        · cases h7 with
          | project h8 h9 h10 => exact .project (h3' hM _ h8) (computed_onto h5.symm (fun q => (h6 q).2 hM) h9) h10
          | projectErr h8 h9 => exact .projectErr (h3' hM _ h8) (computed_onto h5.symm (fun q => (h6 q).2 hM) h9)
          | input hm h8 =>
            simp only [Scan.inputs, List.mem_singleton] at hm
            subst hm; exact .input List.mem_cons_self (h3' hM _ h8)
      · cases h

end Flowtract.GoogleSql.Tree
