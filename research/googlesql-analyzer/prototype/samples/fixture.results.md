# Fixture `testdata/shop`: from the output of `flowtract read` to the model term

Per framework and target: the nodes of the dependency closure in dependency order. The catalog of a node is the hand-written schema of the external sources plus the output columns the analyzer derived for the nodes before it.

## dataform · flowtract-fixture.mart.valid_orders

`flowtract-dev read --framework dataform … --target flowtract-fixture.mart.valid_orders --format json`: exit 0, outcome `delivered`, 27624 bytes, 53 ms. Closure: flowtract-fixture.mart.valid_orders. External sources read: flowtract-fixture.raw.orders.

| node | query | columns in the output of `read` | analyzer | converter | derived output columns |
| --- | --- | --- | --- | --- | --- |
| flowtract-fixture.mart.valid_orders | create | none | accepted | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | order_id INT64, customer_id INT64, amount_cents INT64 |

`dataform__mart.valid_orders__create`

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.col 0), (.col 1), (.col 2)], filter := (.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [(.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.col 3)]), (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 2)])]), orderBy := [], limit := none }
```

Source table as the analyzer was given it: 0 order_id INT64, 1 customer_id INT64, 2 amount_cents INT64, 3 is_cancelled BOOL, 4 ordered_at TYPE_TIMESTAMP, 5 updated_at TYPE_TIMESTAMP.
**Not expressible in the model:** column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType does not have (a row of this table cannot be written as a model Row)

## dataform · flowtract-fixture.mart.customer_revenue

`flowtract-dev read --framework dataform … --target flowtract-fixture.mart.customer_revenue --format json`: exit 0, outcome `delivered`, 27746 bytes, 51 ms. Closure: flowtract-fixture.mart.valid_orders, flowtract-fixture.staging.stg_customers, flowtract-fixture.mart.customer_revenue. External sources read: flowtract-fixture.raw.orders, flowtract-fixture.raw.customers.

| node | query | columns in the output of `read` | analyzer | converter | derived output columns |
| --- | --- | --- | --- | --- | --- |
| flowtract-fixture.mart.valid_orders | create | none | accepted | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | order_id INT64, customer_id INT64, amount_cents INT64 |
| flowtract-fixture.staging.stg_customers | create | none | accepted | rejected · unsupported-type · `outputColumnList[1].column.type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) | customer_id INT64, country STRING |
| flowtract-fixture.mart.customer_revenue | create | none | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter | customer_id INT64, country STRING, revenue_cents INT64 |

`dataform__mart.valid_orders__create`

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.col 0), (.col 1), (.col 2)], filter := (.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [(.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.col 3)]), (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 2)])]), orderBy := [], limit := none }
```

Source table as the analyzer was given it: 0 order_id INT64, 1 customer_id INT64, 2 amount_cents INT64, 3 is_cancelled BOOL, 4 ordered_at TYPE_TIMESTAMP, 5 updated_at TYPE_TIMESTAMP.
**Not expressible in the model:** column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType does not have (a row of this table cannot be written as a model Row)

## dbt · flowtract-fixture.mart.valid_orders

`flowtract-dev read --framework dbt … --target flowtract-fixture.mart.valid_orders --format json`: exit 0, outcome `delivered`, 66170 bytes, 114 ms. Closure: flowtract-fixture.mart.valid_orders. External sources read: flowtract-fixture.raw.orders.

| node | query | columns in the output of `read` | analyzer | converter | derived output columns |
| --- | --- | --- | --- | --- | --- |
| flowtract-fixture.mart.valid_orders | create | amount_cents int64, customer_id int64, order_id int64 | accepted | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | order_id INT64, customer_id INT64, amount_cents INT64 |

`dbt__mart.valid_orders__create`

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.col 0), (.col 1), (.col 2)], filter := (.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [(.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.col 3)]), (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 2)])]), orderBy := [], limit := none }
```

Source table as the analyzer was given it: 0 order_id INT64, 1 customer_id INT64, 2 amount_cents INT64, 3 is_cancelled BOOL, 4 ordered_at TYPE_TIMESTAMP, 5 updated_at TYPE_TIMESTAMP.
**Not expressible in the model:** column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType does not have (a row of this table cannot be written as a model Row)

## dbt · flowtract-fixture.mart.customer_revenue

`flowtract-dev read --framework dbt … --target flowtract-fixture.mart.customer_revenue --format json`: exit 0, outcome `delivered`, 66292 bytes, 108 ms. Closure: flowtract-fixture.staging.stg_customers, flowtract-fixture.mart.valid_orders, flowtract-fixture.mart.customer_revenue. External sources read: flowtract-fixture.raw.customers, flowtract-fixture.raw.orders.

| node | query | columns in the output of `read` | analyzer | converter | derived output columns |
| --- | --- | --- | --- | --- | --- |
| flowtract-fixture.staging.stg_customers | create | none | accepted | rejected · unsupported-type · `outputColumnList[1].column.type` · TYPE_STRING is not a type of the formal model (BOOL and INT64 only) | customer_id INT64, country STRING |
| flowtract-fixture.mart.valid_orders | create | amount_cents int64, customer_id int64, order_id int64 | accepted | **converted-query-only** (query only: column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType…) | order_id INT64, customer_id INT64, amount_cents INT64 |
| flowtract-fixture.mart.customer_revenue | create | none | accepted | rejected · unsupported-node · `…ryStmtNode.query.resolvedProjectScanNode.inputScan.resolvedAggregateScanBaseNode` · this kind of scan has no rule in the converter | customer_id INT64, country STRING, revenue_cents INT64 |

`dbt__mart.valid_orders__create`

```lean
{ source := "flowtract-fixture.raw.orders", select := [(.col 0), (.col 1), (.col 2)], filter := (.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [(.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [(.col 3)]), (.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [(.lit .int64 (some (.int (0)))), (.col 2)])]), orderBy := [], limit := none }
```

Source table as the analyzer was given it: 0 order_id INT64, 1 customer_id INT64, 2 amount_cents INT64, 3 is_cancelled BOOL, 4 ordered_at TYPE_TIMESTAMP, 5 updated_at TYPE_TIMESTAMP.
**Not expressible in the model:** column 4 (ordered_at) has type TYPE_TIMESTAMP, which SqlType does not have (a row of this table cannot be written as a model Row)

## Dataform against dbt

* `mart.valid_orders__create`: the same term from both frameworks

