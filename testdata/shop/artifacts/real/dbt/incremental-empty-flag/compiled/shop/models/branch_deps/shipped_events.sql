
-- depends_on: (select * from `flowtract-fixture`.`mart`.`valid_orders` where false limit 0)

SELECT
  event_id,
  order_id,
  occurred_at
FROM (select * from `flowtract-fixture`.`raw`.`order_events` where false limit 0)
WHERE event_type = 'shipped'

AND order_id IN (SELECT order_id FROM (select * from `flowtract-fixture`.`mart`.`valid_orders` where false limit 0))
AND occurred_at > (SELECT MAX(occurred_at) FROM `flowtract-fixture`.`mart`.`shipped_events`)
