import Flowtract.GoogleSql.Tree.Names.Op

/-! # Flowtract.GoogleSql.Tree.Names.Arr — the names of the functions of `Core.Lib.Arr` and `Core.Builtin.Arr` -/

namespace Flowtract.GoogleSql.Tree

/-- `ARRAY_SLICE` has a definition (`Core.ArrFn.slice`) and no entry: see `Core.sliceOf`.

意味: 配列の関数の表。解析器での関数名と、引数のうち日付や時刻の部分の番号の組から、関数を決める。 -/
def arrOps : List ((String × List Int) × Op) :=
  [(("GoogleSQL:$make_array", []), .fn (.lib (.arr .make))),
   (("GoogleSQL:array_concat", []), .fn (.lib (.arr .concat))),
   (("GoogleSQL:array_to_string", []), .fn (.lib (.arr .toString))),
   (("GoogleSQL:array_reverse", []), .fn (.lib (.arr .reverse))),
   (("GoogleSQL:array_first", []), .fn (.lib (.arr .first))),
   (("GoogleSQL:array_last", []), .fn (.lib (.arr .last))),
   (("GoogleSQL:$array_at_ordinal", []), .fn (.lib (.arr .ordinal))),
   (("GoogleSQL:$safe_array_at_ordinal", []), .safe (.lib (.arr .ordinal))),
   (("GoogleSQL:$in_array", []), .fn (.lib (.arr .inArray))),
   (("GoogleSQL:generate_array", []), .fn (.builtin (.arr .generateArray))),
   (("GoogleSQL:cosine_distance", []), .fn (.builtin (.arr .cosineDistance))),
   (("GoogleSQL:euclidean_distance", []), .fn (.builtin (.arr .euclideanDistance)))]

end Flowtract.GoogleSql.Tree
