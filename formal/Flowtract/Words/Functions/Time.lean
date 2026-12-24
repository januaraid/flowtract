import Flowtract.Words.Functions.Base

/-! # Flowtract.Words.Functions.Time — words for the functions of `Core.Lib.Time` and `Core.Builtin.Time` -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_noun fnUnixMicros : "時刻のマイクロ秒での値（UNIX_MICROS）" := TimeFn.timestampMicros

end Flowtract.Words
