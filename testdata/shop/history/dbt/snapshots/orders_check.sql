{% snapshot orders_check %}
{{ config(
    unique_key='order_id',
    strategy='check',
    check_cols=['amount_cents'],
    updated_at='updated_at',
    hard_deletes='invalidate'
) }}

SELECT
  order_id,
  amount_cents,
  updated_at
FROM {{ source('raw', 'orders') }}
{% endsnapshot %}
