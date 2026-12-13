

SELECT
  event_id,
  order_id,
  event_type,
  occurred_at
FROM `flowtract-fixture`.`raw`.`order_events`

WHERE occurred_at >= TIMESTAMP '2020-01-01 00:00:00+00'
