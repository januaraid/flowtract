

SELECT
  event_id,
  order_id,
  event_type,
  occurred_at
FROM (select * from `flowtract-fixture`.`raw`.`order_events` where false limit 0)

WHERE occurred_at > (SELECT MAX(occurred_at) FROM `flowtract-fixture`.`staging`.`order_events_log`)
