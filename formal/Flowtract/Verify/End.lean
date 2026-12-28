import Flowtract.Verify.Render

/-!
# Flowtract.Verify.End — the document of a run that ends without a result

A run of `verify`, `check` or `instruct` that a limit stopped, that failed, or whose input cannot be
used, prints with `--format json` the document `endDocument`. The verifier runs this definition as it is.
-/

namespace Flowtract.Verify

open Flowtract Flowtract.Translate

/-- How the ends of an invocation are printed: the operation, the target named, and whether
the output is the machine-readable form. Read from the options as typed, so that it is
known also for a command line that is refused.

意味: 実行の終わりの書き方。操作の名前、名指された対象、JSON で書くかどうか。 -/
structure Shape where
  operation : String
  target : String
  json : Bool

def Shape.of (operation : String) (options : List (String × String)) : Shape :=
  { operation, target := (options.lookup Cli.Opt.target.name).getD ""
    json := options.lookup Cli.Opt.format.name == some "json" }

def checkFormat : String := "flowtract-check-output/3"

def instructFormat : String := "flowtract-instruct-output/1"

/-- The member that says how far the run got.

意味: 実行の結果を一言で示す項目。検証は「成立したか」、確認は「検証はしていない」、作業パッケージは「渡したか」。 -/
def standing (operation : String) (o : Cli.Outcome) : String × Adapter.Json :=
  match operation, o with
  | "verify", .verified r => ("established", .bool r.established)
  | "verify", _ => ("established", .bool false)
  | "check", _ => ("verification", .str "none")
  | _, .delivered => ("delivered", .bool true)
  | _, _ => ("delivered", .bool false)

/-- Its name is one of three. -/
theorem standing_name (operation : String) (o : Cli.Outcome) :
    (standing operation o).1 ∈ ["established", "verification", "delivered"] := by
  unfold standing; split <;> simp

/-- **The document of an end without a result** (`--format json`): the same members for
every operation and every kind of end — `schema` (the format of the operation), `message`
(the first line), `exit`, `reason` (`code`, and `text` where there is one), `detail` —
and, so that it cannot be read as a result, `established: false` for `verify`,
`verification: "none"` for `check`, `delivered: false` for `instruct`. `more` is appended
(the names of the files written, for an end that wrote its result with `--out`). `cause`,
where there is one, is a word of the verifier for the rule that ended the run (finer than
`reason.code`, for programs that read the document; the list of the words is in the head
of formal/Verifier/Main.lean); it takes no part in the exit code. `path`, where there is one, is the path
the end is about (a link that is refused, a file that has to be changed), written as the
caller would write it: below the project as typed, or below the directory of a package as
the manifest of the project writes it (`<package NAME>` for an absolute one).

意味: 結果を伴わずに終わった実行の、JSON の文書。どの操作のどの終わり方でも、終了コードと、機械可読の理由を持つ。 -/
def endJson (sh : Shape) (o : Cli.Outcome) (detail : String) (message : String)
    (more : List (String × Adapter.Json) := []) (cause : String := "") (path : String := "") (misread : Bool := false) : Adapter.Json :=
  .obj (
    [("schema", .str (match sh.operation with
        | "verify" => outputFormat
        | "check" => checkFormat
        | _ => instructFormat)),
     ("message", .str message)] ++
    [standing sh.operation o] ++
    [("target", .str sh.target), ("exit", nat (Cli.exitCode o)), ("reason", reasonJson o misread),
     ("detail", .str detail)] ++ (if cause.isEmpty then [] else [("cause", .str cause)]) ++
     (if path.isEmpty then [] else [("path", .str path)]) ++ more)

/-- `endJson` as it is printed. -/
def endDocument (sh : Shape) (o : Cli.Outcome) (detail : String) (message : String)
    (more : List (String × Adapter.Json) := []) (cause : String := "") (path : String := "") (misread : Bool := false) : String :=
  renderDocument (endJson sh o detail message more cause path misread)

/-- 題名: 結果を伴わずに終わった実行の JSON は、終わり方の終了コードと、機械可読の理由を持つ

**The document of an interrupted run says so**: its exit code is the one of the kind of end, and its reason
is `reasonJson`, which differs between the two limits (`interrupted_names_limit`).

変数:
* `sh` — 操作の名前と対象
* `o` — 終わり方。例: 時間の上限による中断
* `detail`、`message` — 詳しい説明と、最初の 1 行
* `more` — 続けて書く項目
* `cause`、`path` — 終わらせた規則の語と、関係する場所
* `mis` — 反例の読み違いの印 -/
theorem endJson_exit (sh : Shape) (o : Cli.Outcome) (detail message : String)
    (more : List (String × Adapter.Json)) (cause path : String) (mis : Bool) :
    (endJson sh o detail message more cause path mis).get? "exit" = some (nat (Cli.exitCode o)) ∧
      (endJson sh o detail message more cause path mis).get? "reason" = some (reasonJson o mis) := by
  have hn := standing_name sh.operation o
  unfold endJson
  generalize standing sh.operation o = p at hn ⊢
  obtain ⟨k, v⟩ := p
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- 題名: 中断・処理の失敗・使えない入力で終わった verify の JSON は、検証が成立したと書かない

変数:
* `target` — 名指された対象
* `json` — JSON で書くか
* `o` — 報告を伴わない終わり方。例: メモリの上限による中断
* `detail`、`message` — 詳しい説明と、最初の 1 行
* `more` — 続けて書く項目
* `cause`、`path` — 終わらせた規則の語と、関係する場所
* `mis` — 反例の読み違いの印 -/
theorem endJson_not_established (target : String) (json : Bool) (o : Cli.Outcome) (h : ∀ r, o ≠ .verified r)
    (detail message : String) (more : List (String × Adapter.Json)) (cause path : String) (mis : Bool) :
    (endJson ⟨"verify", target, json⟩ o detail message more cause path mis).get? "established" = some (.bool false) := by
  cases o <;> first | exact absurd rfl (h _) | rfl

end Flowtract.Verify
