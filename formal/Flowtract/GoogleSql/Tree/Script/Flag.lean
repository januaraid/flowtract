/-!
# Flowtract.GoogleSql.Tree.Script.Flag — the name of the variable that holds a condition

Apart from the reading of a script, because the texts that name a condition for a person (`Translate.conditionName`) go by the same name, and
the screen of the catalog, which writes such texts, does not read scripts.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 条件が成り立ったかどうかを持つ変数の名前。`k` は、`Control.Op.flag` の番号。 -/
def openName (k : Nat) : String := "flowtract_if_" ++ toString k

end Flowtract.GoogleSql.Tree
