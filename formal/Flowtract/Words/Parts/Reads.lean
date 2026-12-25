import Flowtract.Verify.Reads
import Flowtract.Words.Parts.Cases

/-! # Flowtract.Words.Parts.Reads — words for the readings of an input that several statements read -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

reading_phrase rdAdded (a b : Table) : "{b}は、{a}のどの行も失わず、変えずに持つ（ほかの行を持ってもよい）" := Verify.Added a b
reading_phrase rdEveryRead (rs : List String) (P : Table → Prop) : "入力の読み取り{rs}のどの内容も、条件{P}を満たすという前提" := Verify.everyRead rs P
reading_phrase rdFixedRows (rs : List String) (f : Row → Bool) : "条件{f}に当たる行は、入力の読み取り{rs}のどれでも同じであるという前提"
  note "ほかの行については、何も述べない。" := Verify.fixedRows rs f
reading_phrase rdRowsOnlyAdded (rs : List String) : "入力の読み取り{rs}の、先のものから後のものへは、行が加わることだけがあるという前提"
  note "一覧の順を、読まれる順とする。先に読まれた行は、後で消えも変わりもしない。" := Verify.rowsOnlyAdded rs
reading_phrase rdUnchanged (t : String) (rs : List String) : "入力の読み取り{rs}は、どれも同じ行の集まりで、名前{t}はその内容を指すという前提" := Verify.unchanged t rs
reading_phrase rdMeaning (t r : String) (db : Database) : "{db}の、名前{t}の内容だけを、名前{r}の内容に替えたもの" := Verify.meaning t r db

reading_names Flowtract.Verify.plain_any : "t" => "テーブル名", "Given" => "前提が述べること", "Q" => "示した文", "r" => "読み取り"
reading_names Flowtract.Verify.unchanged_realized : "t" => "テーブル名", "rs" => "読み取りの一覧", "r" => "選んだ読み取り", "s" => "読み取り"
reading_names Flowtract.Verify.unchanged_same : "t" => "テーブル名", "rs" => "読み取りの一覧"
reading_names Flowtract.Verify.unchanged_added : "t" => "テーブル名", "rs" => "読み取りの一覧"
reading_names Flowtract.Verify.unchanged_fixed : "t" => "テーブル名", "rs" => "読み取りの一覧", "f" => "変わらない行の条件"

end Flowtract.Words
