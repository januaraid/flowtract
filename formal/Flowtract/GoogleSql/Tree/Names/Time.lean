import Flowtract.GoogleSql.Tree.Names.Op

/-! # Flowtract.GoogleSql.Tree.Names.Time — the names of the functions of `Core.Lib.Time` and `Core.Builtin.Time` -/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 日付と時刻の関数の表。解析器での関数名と、引数のうち日付や時刻の部分の番号の組から、関数を決める。 -/
def timeOps : List ((String × List Int) × Op) :=
  [(("GoogleSQL:current_timestamp", []), .fn .now),
   (("GoogleSQL:unix_micros", []), .fn (.lib (.time .timestampMicros)))]

end Flowtract.GoogleSql.Tree
