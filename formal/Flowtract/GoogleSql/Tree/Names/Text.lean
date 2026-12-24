import Flowtract.GoogleSql.Tree.Names.Op

/-! # Flowtract.GoogleSql.Tree.Names.Text — the names of the functions of `Core.Lib.Text` and `Core.Builtin.Text` -/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 文字列とバイト列の関数の表。解析器での関数名と、引数のうち日付や時刻の部分の番号の組から、関数を決める。 -/
def textOps : List ((String × List Int) × Op) :=
  [(("GoogleSQL:starts_with", []), .fn (.lib (.text .startsWith))),
   (("GoogleSQL:ends_with", []), .fn (.lib (.text .endsWith))),
   (("GoogleSQL:upper", []), .fn (.builtin (.text .upper))),
   (("GoogleSQL:lower", []), .fn (.builtin (.text .lower)))]

end Flowtract.GoogleSql.Tree
