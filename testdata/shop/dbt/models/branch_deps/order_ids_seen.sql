{{ config(materialized='incremental') }}

{% if is_incremental() %}
SELECT order_id FROM {{ source('raw', 'order_events') }}
WHERE order_id NOT IN (SELECT order_id FROM {{ this }})
{% else %}
SELECT order_id FROM {{ ref('stg_orders') }}
{% endif %}
