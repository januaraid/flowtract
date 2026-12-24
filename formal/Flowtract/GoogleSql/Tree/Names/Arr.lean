import Flowtract.GoogleSql.Tree.Names.Op

/-! # Flowtract.GoogleSql.Tree.Names.Arr — the names of the functions of `Core.Lib.Arr` and `Core.Builtin.Arr` -/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 配列の関数の表。解析器での関数名と、引数のうち日付や時刻の部分の番号の組から、関数を決める。 -/
def arrOps : List ((String × List Int) × Op) :=
  [(("GoogleSQL:array_reverse", []), .fn (.lib (.arr .reverse)))]

end Flowtract.GoogleSql.Tree
