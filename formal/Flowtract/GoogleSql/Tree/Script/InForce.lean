import Flowtract.GoogleSql.Tree.Script.Moments

/-!
# Flowtract.GoogleSql.Tree.Script.InForce — the default time zone a statement is read with, and what is written into it

`Scope.zone` is what is known of the default time zone before a statement. Only `SET @@time_zone` changes it (`item_zone`), and a cast that depends on it gets it as
its zone, or as the second argument of the function that stands for it (`castIn_zone`).
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

theorem unzoned_zone (s : Scope) : s.unzoned.zone = s.zone := congrArg (·.2.1) (unzoned_standing s)

theorem inZone_zone (s : Scope) (z : ZoneSet) : (s.inZone z).zone = some z := unzoned_zone _

theorem setOf_zone {s : Scope} {declared : Bool} {names : List String} {q : Stmt} {x : List Original × Scope} (h : s.setOf declared names q = .ok x) :
    x.2.zone = s.zone := by
  unfold Scope.setOf at h
  dsimp only at h
  obtain ⟨_, h⟩ := refuse_passed h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  split at h
  · cases h
  obtain ⟨_, h⟩ := refuse_passed h
  split at h
  · cases h
  cases h
  dsimp only
  split <;> rfl

/-- 意味: 種類 `k` の文の後の既定のタイムゾーン。`before` は、文の前のもの。 -/
def ItemKind.zoneAfter (before : Option ZoneSet) : ItemKind → Option ZoneSet
  | .zone (some z) => some (.named z)
  | .zone none => some .held
  | _ => before

theorem steps_zone {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {read : Msg → V (RawStmt × List (Col × String))} {x : List Original × Scope}
    (h : it.steps env s m read = .ok x) : x.2.zone = it.kind.zoneAfter s.zone := by
  unfold Script.Item.steps at h
  dsimp only at h
  split at h <;> rename_i hk <;> rw [hk]
  · split at h
    · exact setOf_zone h
    · cases h
  · cases h; dsimp only; split <;> rfl
  · cases h; rfl
  · cases h; rfl
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨_, _, _, _, _, rfl⟩ := await_ok h1
    rfl
  · split at h <;> (obtain ⟨_, _, h⟩ := bind_ok.1 h; cases h; rfl)
  · cases h; exact inZone_zone ..
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    unfold Scope.holdZone at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · cases h; exact inZone_zone ..
    · cases h
  · obtain ⟨⟨r, joined⟩, _, h⟩ := bind_ok.1 h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    obtain ⟨r', h2, h3⟩ := told_commands h1
    obtain ⟨_, -, h⟩ := bind_ok.1 h; cases h
    exact congrArg (·.2.1) (commands_standing _ h2)
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact setOf_zone h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact setOf_zone h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact setOf_zone h
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h
    split at h
    · exact setOf_zone h
    · cases h
  · obtain ⟨⟨r, joined⟩, _, h⟩ := bind_ok.1 h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    cases h
    unfold Scope.refilled at h1
    split at h1
    · split at h1
      · cases h1
      · obtain ⟨z, h2, h1⟩ := bind_ok.1 h1
        split at h1
        · split at h1
          · split at h1
            · cases h1; exact congrArg (·.2.1) (commands_standing _ h2)
            · cases h1
          · cases h1
        · cases h1
    · cases h1
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h; rfl
    · cases h

/-- **The zone a statement is read with is the last one that the script set.**

題名: 読めた文の後の既定のタイムゾーンは、`SET @@time_zone` なら、それが書く名前か、それが計算した値であり、ほかの文なら、その前と同じである

計算した値は、変数 `zoneVariable` に入る。名前の書かれた文でも、条件によって実行されるなら、計算した値として扱う。

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文。例: `SET @@time_zone = 'Asia/Tokyo'`
* `m` — 解析器の答え
* `r` — 読んだ結果 -/
theorem item_zone {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) :
    r.2.zone = it.kind.zoneAfter s.zone := by
  obtain ⟨_, _, _, _, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have := steps_zone p.steps
  exact (unzoned_zone z.2).trans this

/-- 意味: 種類 `source` の値を種類 `target` に変える、書式の無い型の変換の代わりに、タイムゾーンを引数に取る関数 `f`。TIMESTAMP からは、変換先の型の名前の関数、DATE と DATETIME からは
`TIMESTAMP`、STRING からは、文字列にタイムゾーンが書かれていないときだけ、渡したものを使う読み取り（`zonedText`）である。 -/
def CastCall (source target f : String) : Prop :=
  (source = "TYPE_TIMESTAMP" ∧ ((target = "TYPE_DATE" ∧ f = "GoogleSQL:date") ∨ (target = "TYPE_DATETIME" ∧ f = "GoogleSQL:datetime") ∨ (target = "TYPE_TIME" ∧ f = "GoogleSQL:time") ∨
      (target = "TYPE_STRING" ∧ f = "GoogleSQL:string"))) ∨
    (target = "TYPE_TIMESTAMP" ∧ (((source = "TYPE_DATE" ∨ source = "TYPE_DATETIME") ∧ f = "GoogleSQL:timestamp") ∨ (source = "TYPE_STRING" ∧ f = zonedText)))

/-- **A cast gets the zone that was set, and nothing else of it is changed.**

題名: タイムゾーンを書き入れた型の変換は、書式があれば、同じ変換にそのタイムゾーンを付けたものであり、書式が無ければ、変換する式とそのタイムゾーンを引数とする、元の型と変換先の型の組で決まる関数の呼び出しである

書式のある変換から除くのは、中身の無い項目 `type_modifiers` だけである。

変数:
* `z` — 書き入れるタイムゾーンの式
* `c` — 型の変換。例: `CAST(created_at AS DATE)`
* `m` — 書き入れた後の式
* `e` — 変換する式
* `f` — 変換の代わりの関数。例: `GoogleSQL:date` -/
theorem castIn_zone {z c m : Msg} (h : castIn z c = some m) : ∃ e to, oneMsg c "expr" = some e ∧ (oneMsg c "parent").bind (oneMsg · "type") = some to ∧
    ((c.get? "format").isSome = true ∧ m = exprMsg "resolved_cast_node" (.mk c.type (c.fields.filter (·.1 != "type_modifiers") ++ [("time_zone", [.msg z])])) ∨
      (c.get? "format") = none ∧ ∃ source f, typeOf 8 e = some source ∧ CastCall (kindOf source) (kindOf to) f ∧
        m = callMsg f [source, simpleMsg "STRING"] [e, z] to (c.get? "return_null_on_error" == some [.bool true])) := by
  obtain ⟨t, fs⟩ := c
  unfold castIn at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨to, ht, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨source, hs, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨e, to, he, ht, ?_⟩
  split at h
  · rename_i v hv
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact .inl ⟨by rw [hv]; rfl, rfl⟩
  · rename_i hv
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> rename_i k1 k2 <;> first
      | exact .inr ⟨hv, source, _, hs, by simp [CastCall, k1, k2], (Option.some.inj h).symm⟩
      | cases h

end Flowtract.GoogleSql.Tree
