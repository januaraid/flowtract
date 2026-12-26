import Flowtract.Verify.EndToEnd
import Flowtract.Verify.Records
import Flowtract.GoogleSql.Core.Merge.Snapshot
import Flowtract.Words.Parts.Reads

/-! # Flowtract.Words.Parts.Moments — words for the moments of the statements of a run and for the identifiers of a dbt snapshot -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

reading_phrase mmFaults (i : Verify.Input) : "{i}の要件体系の文と前提のうち、時点の問題にならない文の時点を名指しするものと、その名前の誤りの一覧" := Verify.momentFaults i
reading_phrase mmUntimed (n : String) (ns : List String) : "名前{n}の文の時点は、名指しできないという誤り（名指しできる文は{ns}）" := Verify.NameFault.untimed n ns
reading_phrase mmConst (c : Spec.ConstInfo) : "{c}の条件が時点を名指しする、実行の文の名前のうち、定義から読めたものの一覧" := c.moments
reading_phrase mmConstOpen (c : Spec.ConstInfo) : "{c}の条件が時点を名指しする文の名前のうちに、定義から読めなかったものがあるか" := c.momentsOpen
reading_phrase mmNamed (i : Verify.Input) (n : String) : "{i}の、要件の文か前提{n}が時点を名指しする、実行の文の名前" := Verify.momentsNamed i n
reading_phrase mmText (i : Verify.Input) (n : String) : "{i}の、要件の文か前提{n}がどの文の時点を名指しするかを述べる、報告の文" := Verify.momentsText i n

reading_phrase snIdText (k : String) (u : Int) : "鍵{k}と更新の時刻{u}から、dbt が記録の識別子のためにハッシュ関数に渡すバイトの並び" := Snapshot.idText k u
reading_phrase snRecordId (k : String) (u : Int) : "鍵{k}と更新の時刻{u}の記録の識別子（dbt_scd_id）" := Snapshot.recordId k u
reading_phrase snIdOf (k t : Expr) : "鍵の式{k}と時刻の式{t}から、dbt が記録の識別子を求める式" := Snapshot.idOf k t
reading_phrase snInsertIf (k : Nat) (c : Expr) : "番号{k}の列に開いた記録の鍵が無いか、条件{c}が成り立つ行を、新しく入れる行に選ぶ条件" := Snapshot.insertIf k c
reading_phrase snEndIf (k l : Nat) (c : Expr) : "番号{k}の鍵の列と番号{l}の鍵の列が等しく、条件{c}が成り立つときに、開いた記録と行とを結ぶ条件" := Snapshot.endIf k l c
reading_phrase snNoEndOf (t : Expr) : "時刻の式{t}から、dbt が、まだ終わっていない記録の終わり（NULL）を求める式" := Snapshot.noEndOf t
reading_phrase snRecordsBefore (t : String) (i : Nat) (s : String) : "snapshot{t}の、実行の前の記録は、どれも、差分を求める文（{s}）を始める時点より前のものである（時刻は列の番号{i}）という前提" := Verify.recordsBefore t i s
reading_phrase snStagingOf (t : String) : "snapshot{t}が差分を求める文" := Verify.stagingOf t

end Flowtract.Words
