import Flowtract.Words.Functions.Base

/-! # Flowtract.Words.Functions.Arr — words for the functions of `Core.Lib.Arr` and `Core.Builtin.Arr` -/

namespace Flowtract.Words
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

reading_noun fnArrayReverse : "配列の逆順（ARRAY_REVERSE）" := ArrFn.reverse

end Flowtract.Words
