{{ config(materialized='table') }}

SELECT
  event_type,
  COUNT(*) AS event_count
FROM {{ ref('order_events_log') }}
GROUP BY event_type
