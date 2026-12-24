import Flowtract.Words.Functions.Base

/-! # Flowtract.Words.Functions.Number — words for the functions of `Core.Lib.Number` and `Core.Builtin.Number` -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_noun fnSignInt : "符号（SIGN）" := NumberFn.signInt

end Flowtract.Words
