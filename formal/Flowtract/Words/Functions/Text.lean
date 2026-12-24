import Flowtract.Words.Functions.Base

/-! # Flowtract.Words.Functions.Text — words for the functions of `Core.Lib.Text` and `Core.Builtin.Text` -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_noun fnStartsWith : "前方一致（STARTS_WITH）" := TextFn.startsWith
reading_noun fnEndsWith : "後方一致（ENDS_WITH）" := TextFn.endsWith
reading_noun fnUpper : "大文字への変換（UPPER）" := TextFact.upper
reading_noun fnLower : "小文字への変換（LOWER）" := TextFact.lower

end Flowtract.Words
