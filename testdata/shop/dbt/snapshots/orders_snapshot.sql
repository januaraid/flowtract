{# Unsupported: a snapshot (slowly changing dimension, type 2). #}
{% snapshot orders_snapshot %}
{{ config(
    unique_key='order_id',
    strategy='timestamp',
    updated_at='updated_at'
) }}

SELECT
  order_id,
  customer_id,
  amount_cents,
  updated_at
FROM {{ source('raw', 'orders') }}
{% endsnapshot %}
