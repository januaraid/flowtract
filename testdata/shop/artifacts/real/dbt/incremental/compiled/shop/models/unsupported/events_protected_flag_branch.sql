

SELECT
  event_id,
  order_id,
  occurred_at
FROM `flowtract-fixture`.`raw`.`order_events`

WHERE occurred_at > (SELECT MAX(occurred_at) FROM `flowtract-fixture`.`mart`.`events_protected_flag_branch`)
