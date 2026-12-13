# Similar statements: what the analyzer merges, what the converter merges

Per group: the statements, the analyzer's verdict, a label of the Resolved AST (equal labels = the analyzer returned byte-identical ASTs, so the difference is lost **before** the converter), the converter's verdict, and a label of the model term (equal labels = same `Query` term).

## inside_model — the query of mart.valid_orders over a table whose columns all have model types, against the real source table

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT order_id, customer_id, amount_cents FROM `flowtract-fixture.raw.orders_narrow` WHERE NOT is_cancelled AND 0 < amount_cents` | accepted | A1 | **converted** | T1 |
| b | `SELECT order_id, customer_id, amount_cents FROM `flowtract-fixture.raw.orders` WHERE NOT is_cancelled AND 0 < amount_cents` | accepted | A2 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T2 |

T1: `{ source := "flowtract-fixture.raw.orders_narrow", select := [(.col 0), (.col 1), (.col 2)], filter := (.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [(.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.col 3)]), (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 2)])]), orderBy := [], limit := none }` — output order_id INT64, customer_id INT64, amount_cents INT64

T2: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0), (.col 1), (.col 2)], filter := (.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [(.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.col 3)]), (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 2)])]), orderBy := [], limit := none }` — output order_id INT64, customer_id INT64, amount_cents INT64

## baseline_spelling — whitespace, comments, keyword case, quoting style, parentheses

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < 10` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| b | `select   order_id from `flowtract-fixture`.`raw`.`orders` -- comment where (amount_cents < (10))` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| c | `SELECT /* block */ `order_id` FROM `flowtract-fixture.raw.orders` WHERE Amount_Cents < 10` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| d | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < 0xA` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.col 2), (.lit .int64 (some (.int (10))))]), orderBy := [], limit := none }` — output order_id INT64

## aliases — column alias, table alias, qualified reference

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT order_id FROM `flowtract-fixture.raw.orders`` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| b | `SELECT order_id AS id FROM `flowtract-fixture.raw.orders`` | accepted | A2 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T2 |
| c | `SELECT o.order_id FROM `flowtract-fixture.raw.orders` AS o` | accepted | A3 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| d | `SELECT order_id AS order_id FROM `flowtract-fixture.raw.orders` o` | accepted | A3 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }` — output order_id INT64

T2: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }` — output id INT64

Note: statements of this group share a `Query` term and differ only in the output column names (the query term of the model has no names; the conversion result carries them).

## select_star — SELECT * against the explicit list

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT * FROM `flowtract-fixture.raw.order_items`` | accepted | A1 | rejected · unsupported-type · `outputColumnList[3].column.type` · TYPE_NUMERIC is not a type of the formal model (BOOL and INT64 only) | — |
| b | `SELECT order_id, product_id, quantity, unit_price FROM `flowtract-fixture.raw.order_items`` | accepted | A1 | rejected · unsupported-type · `outputColumnList[3].column.type` · TYPE_NUMERIC is not a type of the formal model (BOOL and INT64 only) | — |
| c | `SELECT order_id, customer_id, amount_cents, is_cancelled FROM `flowtract-fixture.raw.orders`` | accepted | A2 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| d | `SELECT * EXCEPT (ordered_at, updated_at) FROM `flowtract-fixture.raw.orders`` | accepted | A2 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| e | `SELECT order_id, order_id FROM `flowtract-fixture.raw.orders`` | accepted | A3 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T2 |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0), (.col 1), (.col 2), (.col 3)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }` — output order_id INT64, customer_id INT64, amount_cents INT64, is_cancelled BOOL

T2: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0), (.col 0)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }` — output order_id INT64, order_id INT64

## where_true — no WHERE against WHERE TRUE (the model's query always has a condition)

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT order_id FROM `flowtract-fixture.raw.orders`` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| b | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE TRUE` | accepted | A2 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| c | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE NOT FALSE` | accepted | A3 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T2 |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }` — output order_id INT64

T2: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.lit .bool (some (.bool false)))]), orderBy := [], limit := none }` — output order_id INT64

## cast_unnecessary — a cast to the type the operand already has

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < 10` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| b | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE CAST(amount_cents AS INT64) < 10` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| c | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE SAFE_CAST(amount_cents AS INT64) < 10` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.col 2), (.lit .int64 (some (.int (10))))]), orderBy := [], limit := none }` — output order_id INT64

## cast_vs_safe_cast — CAST against SAFE_CAST, and against no cast

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT CAST(is_cancelled AS INT64) AS x FROM `flowtract-fixture.raw.orders`` | accepted | A1 | rejected · unsupported-node · `query.resolvedProjectScanNode.exprList[0].expr.resolvedCastNode` · this kind of expression has no rule in the converter | — |
| b | `SELECT SAFE_CAST(is_cancelled AS INT64) AS x FROM `flowtract-fixture.raw.orders`` | accepted | A2 | rejected · unsupported-node · `query.resolvedProjectScanNode.exprList[0].expr.resolvedCastNode` · this kind of expression has no rule in the converter | — |
| c | `SELECT is_cancelled AS x FROM `flowtract-fixture.raw.orders`` | accepted | A3 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 3)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }` — output x BOOL

## literal_folding — a literal against expressions the analyzer may fold into a literal

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < 12` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| b | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < CAST('12' AS INT64)` | accepted | A2 | rejected · unsupported-value · `…olvedFunctionCallNode.parent.argumentList[1].resolvedLiteralNode.hasExplicitType` · true — only false has a meaning in the model (a literal with an explicit type (for example a folded CAST) has no rule; see README) | — |
| c | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < CAST(12 AS INT64)` | accepted | A2 | rejected · unsupported-value · `…olvedFunctionCallNode.parent.argumentList[1].resolvedLiteralNode.hasExplicitType` · true — only false has a meaning in the model (a literal with an explicit type (for example a folded CAST) has no rule; see README) | — |
| d | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < 6 + 6` | accepted | A3 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T2 |
| e | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < +12` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| f | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < INT64 '12'` | rejected: Syntax error: Expected end of input but got string literal '12' [at 1:80] | — | — | — |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.col 2), (.lit .int64 (some (.int (12))))]), orderBy := [], limit := none }` — output order_id INT64

T2: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.col 2), (.call ⟨"$add", false⟩ ⟨[.int64, .int64], .int64⟩ [(.lit .int64 (some (.int (6)))), (.lit .int64 (some (.int (6))))])]), orderBy := [], limit := none }` — output order_id INT64

## negative_literal — a negative literal against unary minus

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < -12` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| b | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < - 12` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| c | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < -(12)` | accepted | A2 | rejected · unsupported-function · `…entList[1].resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:$unary_minus with signature id 84 (INT64) -> INT64 is not in the converter's list of built-in functions | — |
| d | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < 0 - 12` | accepted | A3 | rejected · unsupported-function · `…entList[1].resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:$subtract with signature id 48 (INT64, INT64) -> INT64 is not in the converter's list of built-in functions | — |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.col 2), (.lit .int64 (some (.int (-12))))]), orderBy := [], limit := none }` — output order_id INT64

## implicit_coercion — INT64 operand coerced to FLOAT64 against an explicit cast and against no coercion

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT product_id FROM `flowtract-fixture.raw.products` WHERE weight_kg < product_id` | accepted | A1 | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_DOUBLE is not a type of the formal model (BOOL and INT64 only) | — |
| b | `SELECT product_id FROM `flowtract-fixture.raw.products` WHERE weight_kg < CAST(product_id AS FLOAT64)` | accepted | A1 | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_DOUBLE is not a type of the formal model (BOOL and INT64 only) | — |
| c | `SELECT product_id FROM `flowtract-fixture.raw.products` WHERE product_id < 12` | accepted | A2 | **converted-query-only** (query only: column 1 (name) has type TYPE_STRING, which SqlType does not…) | T1 |
| d | `SELECT product_id FROM `flowtract-fixture.raw.products` WHERE product_id < 12.0` | accepted | A3 | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_DOUBLE is not a type of the formal model (BOOL and INT64 only) | — |
| e | `SELECT product_id FROM `flowtract-fixture.raw.products` WHERE CAST(product_id AS FLOAT64) < 12.0` | accepted | A3 | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_DOUBLE is not a type of the formal model (BOOL and INT64 only) | — |
| f | `SELECT product_id FROM `flowtract-fixture.raw.products` WHERE weight_kg < 12` | accepted | A4 | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_DOUBLE is not a type of the formal model (BOOL and INT64 only) | — |
| g | `SELECT product_id FROM `flowtract-fixture.raw.products` WHERE weight_kg < 12.0` | accepted | A5 | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_DOUBLE is not a type of the formal model (BOOL and INT64 only) | — |

T1: `{ source := "flowtract-fixture.raw.products", select := [(.col 0)], filter := (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.col 0), (.lit .int64 (some (.int (12))))]), orderBy := [], limit := none }` — output product_id INT64

## arithmetic_coercion — INT64 + INT64 against INT64 + FLOAT64 literal

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT amount_cents + 1 AS x FROM `flowtract-fixture.raw.orders`` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| b | `SELECT amount_cents + 1.0 AS x FROM `flowtract-fixture.raw.orders`` | accepted | A2 | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_DOUBLE is not a type of the formal model (BOOL and INT64 only) | — |
| c | `SELECT 1 + amount_cents AS x FROM `flowtract-fixture.raw.orders`` | accepted | A3 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T2 |
| d | `SELECT amount_cents + NUMERIC '1' AS x FROM `flowtract-fixture.raw.orders`` | accepted | A4 | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_NUMERIC is not a type of the formal model (BOOL and INT64 only) | — |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.call ⟨"$add", false⟩ ⟨[.int64, .int64], .int64⟩ [(.col 2), (.lit .int64 (some (.int (1))))])], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }` — output x INT64

T2: `{ source := "flowtract-fixture.raw.orders", select := [(.call ⟨"$add", false⟩ ⟨[.int64, .int64], .int64⟩ [(.lit .int64 (some (.int (1)))), (.col 2)])], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }` — output x INT64

## null_handling — comparison with NULL, IS NULL, IS [NOT] DISTINCT FROM, IFNULL, COALESCE

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents = customer_id` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| b | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents IS NOT DISTINCT FROM customer_id` | accepted | A2 | rejected · unsupported-function · `…filterExpr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:$is_not_distinct_from with signature id 272 (INT64, INT64) -> BOOL is not in the converter's list of built-in functions | — |
| c | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents IS NULL` | accepted | A3 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T2 |
| d | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents = NULL` | rejected: Operands of = cannot be literal NULL [at 1:74] | — | — | — |
| e | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents = CAST(NULL AS INT64)` | accepted | A4 | rejected · unsupported-value · `…olvedFunctionCallNode.parent.argumentList[1].resolvedLiteralNode.hasExplicitType` · true — only false has a meaning in the model (a literal with an explicit type (for example a folded CAST) has no rule; see README) | — |
| f | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents IS NOT NULL` | accepted | A5 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T3 |
| g | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE NOT (amount_cents IS NULL)` | accepted | A5 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T3 |
| h | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE NOT amount_cents IS NULL` | accepted | A5 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T3 |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$equal", false⟩ ⟨[.int64, .int64], .bool⟩ [(.col 2), (.col 1)]), orderBy := [], limit := none }` — output order_id INT64

T2: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$is_null", false⟩ ⟨[.int64], .bool⟩ [(.col 2)]), orderBy := [], limit := none }` — output order_id INT64

T3: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.call ⟨"$is_null", false⟩ ⟨[.int64], .bool⟩ [(.col 2)])]), orderBy := [], limit := none }` — output order_id INT64

## null_functions — IFNULL, COALESCE, IF, CASE over the same operands

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT amount_cents AS x FROM `flowtract-fixture.raw.orders`` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| b | `SELECT IFNULL(amount_cents, 0) AS x FROM `flowtract-fixture.raw.orders`` | accepted | A2 | rejected · unsupported-function · `…st[0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:ifnull with signature id 1102 (INT64, INT64) -> INT64 is not in the converter's list of built-in functions | — |
| c | `SELECT COALESCE(amount_cents, 0) AS x FROM `flowtract-fixture.raw.orders`` | accepted | A3 | rejected · unsupported-function · `…st[0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:coalesce with signature id 1101 (INT64, INT64) -> INT64 is not in the converter's list of built-in functions | — |
| d | `SELECT IF(amount_cents IS NULL, 0, amount_cents) AS x FROM `flowtract-fixture.raw.orders`` | accepted | A4 | rejected · unsupported-function · `…st[0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:if with signature id 1100 (BOOL, INT64, INT64) -> INT64 is not in the converter's list of built-in functions | — |
| e | `SELECT CASE WHEN amount_cents IS NULL THEN 0 ELSE amount_cents END AS x FROM `flowtract-fixture.raw.orders`` | accepted | A5 | rejected · unsupported-function · `…st[0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:$case_no_value with signature id 6 (BOOL, INT64, INT64) -> INT64 is not in the converter's list of built-in functions | — |
| f | `SELECT NULLIF(amount_cents, 0) AS x FROM `flowtract-fixture.raw.orders`` | accepted | A6 | rejected · unsupported-function · `…st[0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:nullif with signature id 1103 (INT64, INT64) -> INT64 is not in the converter's list of built-in functions | — |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 2)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }` — output x INT64

## comparison_spelling — != against <>, NOT (=), and mirrored comparisons

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents != customer_id` | accepted | A1 | rejected · unsupported-function · `…filterExpr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:$not_equal with signature id 109 (INT64, INT64) -> BOOL is not in the converter's list of built-in functions | — |
| b | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents <> customer_id` | accepted | A1 | rejected · unsupported-function · `…filterExpr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:$not_equal with signature id 109 (INT64, INT64) -> BOOL is not in the converter's list of built-in functions | — |
| c | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE NOT (amount_cents = customer_id)` | accepted | A2 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| d | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < customer_id` | accepted | A3 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T2 |
| e | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE customer_id > amount_cents` | accepted | A4 | rejected · unsupported-function · `…filterExpr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:$greater with signature id 107 (INT64, INT64) -> BOOL is not in the converter's list of built-in functions | — |
| f | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE NOT (amount_cents >= customer_id)` | accepted | A5 | rejected · unsupported-function · `…entList[0].resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:$greater_or_equal with signature id 108 (INT64, INT64) -> BOOL is not in the converter's list of built-in functions | — |
| g | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE customer_id = amount_cents` | accepted | A6 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T3 |
| h | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents = customer_id` | accepted | A7 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T4 |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.call ⟨"$equal", false⟩ ⟨[.int64, .int64], .bool⟩ [(.col 2), (.col 1)])]), orderBy := [], limit := none }` — output order_id INT64

T2: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.col 2), (.col 1)]), orderBy := [], limit := none }` — output order_id INT64

T3: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$equal", false⟩ ⟨[.int64, .int64], .bool⟩ [(.col 1), (.col 2)]), orderBy := [], limit := none }` — output order_id INT64

T4: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$equal", false⟩ ⟨[.int64, .int64], .bool⟩ [(.col 2), (.col 1)]), orderBy := [], limit := none }` — output order_id INT64

## connectives — order and grouping of AND / OR operands

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE NOT is_cancelled AND 0 < amount_cents` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| b | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE 0 < amount_cents AND NOT is_cancelled` | accepted | A2 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T2 |
| c | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE NOT is_cancelled AND 0 < amount_cents AND 0 < customer_id` | accepted | A3 | rejected · no-registry-entry · `…ilterExpr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature` · $and (BOOL, BOOL, BOOL) -> BOOL has no usable entry in Registry.core | — |
| d | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE (NOT is_cancelled AND 0 < amount_cents) AND 0 < customer_id` | accepted | A4 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T3 |
| e | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE NOT is_cancelled AND (0 < amount_cents AND 0 < customer_id)` | accepted | A5 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T4 |
| f | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE NOT is_cancelled OR 0 < amount_cents` | accepted | A6 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T5 |
| g | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE NOT (is_cancelled AND 0 < amount_cents)` | accepted | A7 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T6 |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [(.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.col 3)]), (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 2)])]), orderBy := [], limit := none }` — output order_id INT64

T2: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [(.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 2)]), (.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.col 3)])]), orderBy := [], limit := none }` — output order_id INT64

T3: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [(.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [(.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.col 3)]), (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 2)])]), (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 1)])]), orderBy := [], limit := none }` — output order_id INT64

T4: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [(.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.col 3)]), (.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [(.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 2)]), (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 1)])])]), orderBy := [], limit := none }` — output order_id INT64

T5: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$or", false⟩ ⟨[.bool, .bool], .bool⟩ [(.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.col 3)]), (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 2)])]), orderBy := [], limit := none }` — output order_id INT64

T6: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [(.col 3), (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 2)])])]), orderBy := [], limit := none }` — output order_id INT64

## between_in — BETWEEN and IN against their expansions

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents BETWEEN 1 AND 5` | accepted | A1 | rejected · unsupported-function · `…filterExpr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:$between with signature id 110 (INT64, INT64, INT64) -> BOOL is not in the converter's list of built-in functions | — |
| b | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE 1 <= amount_cents AND amount_cents <= 5` | accepted | A2 | rejected · unsupported-function · `…entList[0].resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:$less_or_equal with signature id 106 (INT64, INT64) -> BOOL is not in the converter's list of built-in functions | — |
| c | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents IN (1)` | accepted | A3 | rejected · unsupported-function · `…filterExpr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.function` · GoogleSQL:$in with signature id 100 (INT64, INT64) -> BOOL is not in the converter's list of built-in functions | — |
| d | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents = 1` | accepted | A4 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$equal", false⟩ ⟨[.int64, .int64], .bool⟩ [(.col 2), (.lit .int64 (some (.int (1))))]), orderBy := [], limit := none }` — output order_id INT64

## safe_prefix — ABS against SAFE.ABS, and function name case

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT ABS(amount_cents) AS x FROM `flowtract-fixture.raw.orders`` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| b | `SELECT SAFE.ABS(amount_cents) AS x FROM `flowtract-fixture.raw.orders`` | accepted | A2 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T2 |
| c | `SELECT abs(amount_cents) AS x FROM `flowtract-fixture.raw.orders`` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| d | `SELECT ABS(weight_kg) AS x FROM `flowtract-fixture.raw.products`` | accepted | A3 | rejected · unsupported-type · `…0].expr.resolvedFunctionCallBaseNode.resolvedFunctionCallNode.parent.parent.type` · TYPE_DOUBLE is not a type of the formal model (BOOL and INT64 only) | — |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.call ⟨"ABS", false⟩ ⟨[.int64], .int64⟩ [(.col 2)])], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }` — output x INT64

T2: `{ source := "flowtract-fixture.raw.orders", select := [(.call ⟨"ABS", true⟩ ⟨[.int64], .int64⟩ [(.col 2)])], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }` — output x INT64

## distinct — SELECT against SELECT DISTINCT / GROUP BY

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT customer_id FROM `flowtract-fixture.raw.orders`` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| b | `SELECT DISTINCT customer_id FROM `flowtract-fixture.raw.orders`` | accepted | A2 | rejected · unsupported-node · `query.resolvedAggregateScanBaseNode` · the query must be a projection over a table scan or a filter | — |
| c | `SELECT customer_id FROM `flowtract-fixture.raw.orders` GROUP BY customer_id` | accepted | A3 | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter | — |
| d | `SELECT ALL customer_id FROM `flowtract-fixture.raw.orders`` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 1)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }` — output customer_id INT64

## order_limit — ORDER BY and LIMIT at the top and in a subquery

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT order_id FROM `flowtract-fixture.raw.orders`` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| b | `SELECT order_id FROM `flowtract-fixture.raw.orders` ORDER BY order_id` | accepted | A2 | rejected · unsupported-node · `query.resolvedOrderByScanNode` · the query must be a projection over a table scan or a filter | — |
| c | `SELECT order_id FROM `flowtract-fixture.raw.orders` LIMIT 10` | accepted | A3 | rejected · unsupported-node · `query.resolvedLimitOffsetScanNode` · the query must be a projection over a table scan or a filter | — |
| d | `SELECT order_id FROM (SELECT order_id FROM `flowtract-fixture.raw.orders`)` | accepted | A4 | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedProjectScanNode` · this kind of scan has no rule in the converter | — |
| e | `SELECT order_id FROM (SELECT order_id FROM `flowtract-fixture.raw.orders` ORDER BY order_id)` | accepted | A5 | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedOrderByScanNode` · this kind of scan has no rule in the converter | — |
| f | `SELECT order_id FROM (SELECT order_id FROM `flowtract-fixture.raw.orders` ORDER BY order_id LIMIT 10)` | accepted | A6 | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedLimitOffsetScanNode` · this kind of scan has no rule in the converter | — |
| g | `WITH t AS (SELECT order_id FROM `flowtract-fixture.raw.orders`) SELECT order_id FROM t` | accepted | A7 | rejected · unsupported-node · `query.resolvedWithScanNode` · the query must be a projection over a table scan or a filter | — |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }` — output order_id INT64

## join_type — INNER, LEFT and comma joins

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT o.order_id FROM `flowtract-fixture.raw.orders` o JOIN `flowtract-fixture.raw.customers` c ON o.customer_id = c.customer_id` | accepted | A1 | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedJoinScanNode` · this kind of scan has no rule in the converter | — |
| b | `SELECT o.order_id FROM `flowtract-fixture.raw.orders` o LEFT JOIN `flowtract-fixture.raw.customers` c ON o.customer_id = c.customer_id` | accepted | A2 | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedJoinScanNode` · this kind of scan has no rule in the converter | — |
| c | `SELECT o.order_id FROM `flowtract-fixture.raw.orders` o, `flowtract-fixture.raw.customers` c WHERE o.customer_id = c.customer_id` | accepted | A3 | rejected · unsupported-node · `…dProjectScanNode.inputScan.resolvedFilterScanNode.inputScan.resolvedJoinScanNode` · a filter has a rule only directly over a table scan | — |
| d | `SELECT o.order_id FROM `flowtract-fixture.raw.orders` o INNER JOIN `flowtract-fixture.raw.customers` c USING (customer_id)` | accepted | A4 | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedJoinScanNode` · this kind of scan has no rule in the converter | — |

## hints — statement hint, table hint, TABLESAMPLE, FOR SYSTEM_TIME

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT order_id FROM `flowtract-fixture.raw.orders`` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| b | `@{ num_workers = 1 } SELECT order_id FROM `flowtract-fixture.raw.orders`` | accepted | A2 | rejected · unconsumed-field · `parent` · the field is present and the converter has no rule for it; value {"hintList":[{"assignmentOp":"DEFAULT_ASSIGN","name":"num_workers","qualifi | — |
| c | `SELECT order_id FROM `flowtract-fixture.raw.orders` @{ force_index = idx }` | accepted | A3 | rejected · unconsumed-field · `…de.query.resolvedProjectScanNode.inputScan.resolvedTableScanNode.parent.hintList` · the field is present and the converter has no rule for it; value [{"assignmentOp":"DEFAULT_ASSIGN","name":"force_index","qualifier":"","valu | — |
| d | `SELECT order_id FROM `flowtract-fixture.raw.orders` TABLESAMPLE SYSTEM (10 PERCENT)` | accepted | A4 | rejected · unsupported-node · `query.resolvedProjectScanNode.inputScan.resolvedSampleScanNode` · this kind of scan has no rule in the converter | — |
| e | `SELECT order_id FROM `flowtract-fixture.raw.orders` FOR SYSTEM_TIME AS OF TIMESTAMP '2026-01-01 00:00:00+00'` | accepted | A5 | rejected · unconsumed-field · `….query.resolvedProjectScanNode.inputScan.resolvedTableScanNode.forSystemTimeExpr` · the field is present and the converter has no rule for it; value {"resolvedLiteralNode":{"floatLiteralId":"0","hasExplicitType":true,"parent | — |
| f | `SELECT AS STRUCT order_id FROM `flowtract-fixture.raw.orders`` | accepted | A6 | rejected · unsupported-value · `isValueTable` · true — only false has a meaning in the model (the result is a table with columns) | — |
| g | `SELECT AS VALUE order_id FROM `flowtract-fixture.raw.orders`` | accepted | A7 | rejected · unsupported-value · `isValueTable` · true — only false has a meaning in the model (the result is a table with columns) | — |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.lit .bool (some (.bool true))), orderBy := [], limit := none }` — output order_id INT64

## timestamp_literal — TIMESTAMP literals with and without a time zone (the analyzer folds them with its default time zone, here UTC)

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE ordered_at < TIMESTAMP '2026-01-01 00:00:00'` | accepted | A1 | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) | — |
| b | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE ordered_at < TIMESTAMP '2026-01-01 00:00:00+00'` | accepted | A1 | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) | — |
| c | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE ordered_at < TIMESTAMP '2026-01-01 00:00:00 America/Los_Angeles'` | rejected: Invalid TIMESTAMP literal [at 1:72] | — | — | — |
| d | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE ordered_at < '2026-01-01 00:00:00'` | accepted | A2 | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) | — |
| e | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE ordered_at < TIMESTAMP '2026-01-01 09:00:00+09'` | accepted | A1 | rejected · unsupported-type · `…dFunctionCallBaseNode.resolvedFunctionCallNode.parent.signature.argument[0].type` · TYPE_TIMESTAMP is not a type of the formal model (BOOL and INT64 only) | — |

## int64_bounds — literals at the edge of INT64 and arithmetic the analyzer could fold

| | SQL | analyzer | AST | converter | term |
| --- | --- | --- | --- | --- | --- |
| a | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < 9223372036854775807` | accepted | A1 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T1 |
| b | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < 9223372036854775806 + 1` | accepted | A2 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T2 |
| c | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < -9223372036854775808` | accepted | A3 | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | T3 |
| d | `SELECT order_id FROM `flowtract-fixture.raw.orders` WHERE amount_cents < 9223372036854775808` | rejected: Invalid integer literal: 9223372036854775808 [at 1:74] | — | — | — |

T1: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.col 2), (.lit .int64 (some (.int (9223372036854775807))))]), orderBy := [], limit := none }` — output order_id INT64

T2: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.col 2), (.call ⟨"$add", false⟩ ⟨[.int64, .int64], .int64⟩ [(.lit .int64 (some (.int (9223372036854775806)))), (.lit .int64 (some (.int (1))))])]), orderBy := [], limit := none }` — output order_id INT64

T3: `{ source := "flowtract-fixture.raw.orders", select := [(.col 0)], filter := (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.col 2), (.lit .int64 (some (.int (-9223372036854775808))))]), orderBy := [], limit := none }` — output order_id INT64

## Pairs the analyzer maps to the same Resolved AST

* baseline_spelling: a = b
* baseline_spelling: a = c
* baseline_spelling: a = d
* baseline_spelling: b = c
* baseline_spelling: b = d
* baseline_spelling: c = d
* aliases: c = d
* select_star: a = b
* select_star: c = d
* cast_unnecessary: a = b
* cast_unnecessary: a = c
* cast_unnecessary: b = c
* literal_folding: a = e
* literal_folding: b = c
* negative_literal: a = b
* implicit_coercion: a = b
* implicit_coercion: d = e
* null_handling: f = g
* null_handling: f = h
* null_handling: g = h
* comparison_spelling: a = b
* safe_prefix: a = c
* distinct: a = d
* timestamp_literal: a = b
* timestamp_literal: a = e
* timestamp_literal: b = e

## Pairs with different ASTs that the converter maps to the same result

* aliases: a = c  (different ASTs, same term)
* aliases: a = d  (different ASTs, same term)
* where_true: a = b  (different ASTs, same term)

```json
{
 "statements": 113,
 "helper_process_ms": [
  2305,
  2303
 ],
 "converter_process_ms": [
  317,
  171
 ],
 "module_load_ms": 1819.818,
 "init_ms": 2.542,
 "determinism": {
  "files_compared": 336,
  "identical": true
 },
 "by_class": {
  "analyzer rejected": 4,
  "converted": 1,
  "converted-query-only": 54,
  "converter rejected: no-registry-entry": 1,
  "converter rejected: unconsumed-field": 3,
  "converter rejected: unsupported-function": 15,
  "converter rejected: unsupported-node": 15,
  "converter rejected: unsupported-type": 15,
  "converter rejected: unsupported-value": 5
 },
 "handover_bytes": {
  "median": 4437,
  "p95": 6317,
  "max": 8290
 },
 "response_pb_bytes": {
  "median": 1039,
  "p95": 1489,
  "max": 1960
 },
 "ms_per_statement": {
  "encode": {
   "median": 0.383,
   "p95": 0.417,
   "max": 0.634
  },
  "analyze": {
   "median": 2.069,
   "p95": 2.419,
   "max": 7.113
  },
  "to_json": {
   "median": 0.525,
   "p95": 0.646,
   "max": 1.455
  },
  "lean_parse": {
   "median": 0.028,
   "p95": 0.039,
   "max": 0.056
  },
  "lean_convert": {
   "median": 0.05,
   "p95": 0.084,
   "max": 0.098
  }
 }
}
```

