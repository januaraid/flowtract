

SELECT
  event_type,
  COUNT(*) AS event_count
FROM `flowtract-fixture`.`staging`.`order_events_log`
GROUP BY event_type