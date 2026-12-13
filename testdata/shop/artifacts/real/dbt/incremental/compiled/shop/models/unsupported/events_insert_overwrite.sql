

SELECT
  event_id,
  order_id,
  occurred_at
FROM `flowtract-fixture`.`raw`.`order_events`

WHERE occurred_at >= TIMESTAMP_SUB(CURRENT_TIMESTAMP(), INTERVAL 2 DAY)
