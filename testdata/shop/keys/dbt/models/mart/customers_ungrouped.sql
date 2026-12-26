-- Wrong on purpose: the GROUP BY is missing, so that a customer with two orders breaks the primary key of the contract.
{{ config(materialized='table') }}

SELECT customer_id, amount_cents AS largest_cents
FROM {{ source("raw", "orders") }}
