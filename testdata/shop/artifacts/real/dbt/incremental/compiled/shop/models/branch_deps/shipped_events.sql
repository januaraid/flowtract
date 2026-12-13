
-- depends_on: `flowtract-fixture`.`mart`.`valid_orders`

SELECT
  event_id,
  order_id,
  occurred_at
FROM `flowtract-fixture`.`raw`.`order_events`
WHERE event_type = 'shipped'

AND order_id IN (SELECT order_id FROM `flowtract-fixture`.`mart`.`valid_orders`)
AND occurred_at > (SELECT MAX(occurred_at) FROM `flowtract-fixture`.`mart`.`shipped_events`)
