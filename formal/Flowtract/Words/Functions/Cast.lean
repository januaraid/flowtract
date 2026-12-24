import Flowtract.Words.Functions.Base

/-! # Flowtract.Words.Functions.Cast — words for the functions of `Core.Lib.Cast` and `Core.Builtin.Cast` -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_noun fnBoolToInt : "BOOL から INT64 への変換" := CastFn.boolToInt

end Flowtract.Words
