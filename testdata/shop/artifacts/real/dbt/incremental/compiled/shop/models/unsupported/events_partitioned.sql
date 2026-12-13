

SELECT
  event_id,
  order_id,
  event_type,
  occurred_at
FROM `flowtract-fixture`.`raw`.`order_events`

WHERE occurred_at >= TIMESTAMP_SUB(CURRENT_TIMESTAMP(), INTERVAL 7 DAY)
