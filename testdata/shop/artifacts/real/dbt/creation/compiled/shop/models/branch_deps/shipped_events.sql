
-- depends_on: `flowtract-fixture`.`mart`.`valid_orders`

SELECT
  event_id,
  order_id,
  occurred_at
FROM `flowtract-fixture`.`raw`.`order_events`
WHERE event_type = 'shipped'
