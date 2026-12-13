{{ config(materialized='incremental') }}
-- depends_on: {{ ref('valid_orders') }}

SELECT
  event_id,
  order_id,
  occurred_at
FROM {{ source('raw', 'order_events') }}
WHERE event_type = 'shipped'
{% if is_incremental() %}
AND order_id IN (SELECT order_id FROM {{ ref('valid_orders') }})
AND occurred_at > (SELECT MAX(occurred_at) FROM {{ this }})
{% endif %}
