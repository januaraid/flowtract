import Flowtract.Reading.Ja
import Shop.Requirements
import Shop.CounterexampleTest.Requirements

/-!
# Shop.Words — the words of the shop for the Japanese readings

How the readings of the requirements call the definitions and variables of this project.
Nothing here changes a definition or a proof, and no other module needs this one: without it
the readings show the identifiers. A phrase is a pattern and a template; that the sentence
leads back to the proposition is checked when the catalog is made, and whether the words say
what the definition means is for a person to judge.
-/

namespace Shop

open Flowtract Flowtract.Sql

reading_noun validOrdersColumnsWords : "有効な注文の表の列" note "order_id、customer_id、amount_cents。どれも INT64。" := validOrdersColumns
reading_noun ordersTableWords : "注文の入力テーブル名" note "flowtract-fixture.raw.orders" := ordersTable
reading_phrase qualifiesWords (order : Row) : "{order}は有効な注文である"
  note "取消でなく（取消の列が FALSE。NULL は有効としない）、金額が NULL でない正の数である注文の行。" := qualifies order = true
reading_phrase qualifiesValueWords (order : Row) : "{order}が有効な注文かどうか" := qualifies order
reading_noun qualifiesFnWords : "有効な注文かどうかの判定" := qualifies
reading_noun outputOfFnWords : "注文の行から出力行を作る関数" := outputOf
reading_phrase outputOfWords (order : Row) : "{order}から作る出力行"
  note "注文の行の先頭の 3 つの値（注文番号、顧客番号、金額）。" := outputOf order
reading_phrase expectedRowsWords (orders : Table) : "{orders}のうち有効な注文から作る出力行の一覧"
  note "有効な注文の行それぞれについて、出力行を 1 つずつ。" := expectedRows orders
reading_noun amountsPositiveWords : "要件『金額は正』" := amountsPositive
reading_noun onlyQualifyingWords : "要件『有効な注文だけ』" := onlyQualifyingOrders
reading_noun allQualifyingWords : "要件『有効な注文はすべて』" := allQualifyingOrders

reading_noun amountsAtLeastHundredWords : "要件『金額は 100 以上』" := CounterexampleTest.amountsAtLeastHundred
reading_noun noZeroAmountOrdersWords : "前提『金額が 0 の注文は無い』（反例の検査用）" := CounterexampleTest.noZeroAmountOrders

reading_names qualifies : order => "注文の行", amount => "金額"
reading_names outputOf : order => "注文の行"
reading_names expectedRows : orders => "注文の一覧"
reading_names amountsPositive : output => "最終テーブル", amount => "金額"
reading_names onlyQualifyingOrders : output => "最終テーブル", orders => "注文の一覧"
reading_names allQualifyingOrders : output => "最終テーブル", orders => "注文の一覧"
reading_names CounterexampleTest.amountsAtLeastHundred : output => "最終テーブル", amount => "金額"
reading_names CounterexampleTest.noZeroAmountOrders : orders => "注文の一覧", order => "注文の行"

-- A function over a row of the orders table: its columns are called by the names of this table.
reading_rows qualifies : order => "flowtract-fixture.raw.orders"

end Shop
