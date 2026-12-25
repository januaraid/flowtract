/-!
# Flowtract.Ask — what somebody has to confirm, once

An outside premise is a list of asks. Its short text (the text report, the list of the catalog) and its full text (the JSON report, a saved
result), in both languages, are built from this one list. So a condition cannot get into one of them only.

意味: 外部で確認することを、1 つずつ並べたもの。短い文と全文を、同じ一覧から、英語でも日本語でも組み立てる。全文は、それに説明を加えたものである。
だから、条件が、どれか 1 つの文だけに書かれることは無い。
-/

namespace Flowtract

/-- **One thing to confirm.** `en` and `ja` state the whole condition; `more` and `moreJa` explain it and ask for nothing.

意味: 外部で確認すること 1 つ。`en`、`ja` は、確認する条件をすべて述べる文。`more`、`moreJa` は、説明であり、条件を加えない。 -/
structure Ask where
  en : String
  ja : String := ""
  more : String := ""
  moreJa : String := ""
  deriving DecidableEq, Repr

/-- 意味: 確認すること 1 つの全文。条件の後に説明が続く。 -/
def Ask.text (a : Ask) : String := if a.more.isEmpty then a.en else a.en ++ " " ++ a.more

/-- 意味: 前提の全文（英語）。確認することを順に、説明とともに書く。 -/
def Ask.full : List Ask → String
  | [] => ""
  | [a] => a.text
  | a :: as => a.text ++ " " ++ Ask.full as

/-- 意味: 前提の全文（日本語）。 -/
def Ask.fullJa (as : List Ask) : String := String.join (as.map fun a => a.ja ++ a.moreJa)

end Flowtract
