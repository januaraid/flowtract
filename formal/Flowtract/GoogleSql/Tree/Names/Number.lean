import Flowtract.GoogleSql.Tree.Names.Op

/-! # Flowtract.GoogleSql.Tree.Names.Number — the names of the functions of `Core.Lib.Number` and `Core.Builtin.Number` -/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 数の関数の表。解析器での関数名と、引数のうち日付や時刻の部分の番号の組から、関数を決める。 -/
def numberOps : List ((String × List Int) × Op) :=
  [(("GoogleSQL:sign", []), .fn (.lib (.number .signInt)))]

end Flowtract.GoogleSql.Tree
