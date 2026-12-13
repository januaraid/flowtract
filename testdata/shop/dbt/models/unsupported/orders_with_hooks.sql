{{ config(
    materialized='table',
    pre_hook="SELECT 1",
    post_hook=["GRANT `roles/bigquery.dataViewer` ON TABLE {{ this }} TO 'group:analysts@example.com'"]
) }}

SELECT
  order_id,
  customer_id,
  amount_cents
FROM {{ source('raw', 'orders') }}
WHERE 0 < amount_cents
