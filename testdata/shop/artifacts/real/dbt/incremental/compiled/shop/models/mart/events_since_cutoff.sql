

SELECT
  event_id,
  order_id,
  event_type,
  occurred_at
FROM `flowtract-fixture`.`raw`.`order_events`

WHERE occurred_at > (SELECT MAX(occurred_at) FROM `flowtract-fixture`.`mart`.`events_since_cutoff`)
