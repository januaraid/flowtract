

SELECT
  event_type,
  COUNT(*) AS event_count
FROM (select * from `flowtract-fixture`.`staging`.`order_events_log` where false limit 0)
GROUP BY event_type