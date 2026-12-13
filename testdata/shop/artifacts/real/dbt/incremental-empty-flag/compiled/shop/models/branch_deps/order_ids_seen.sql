


SELECT order_id FROM (select * from `flowtract-fixture`.`raw`.`order_events` where false limit 0)
WHERE order_id NOT IN (SELECT order_id FROM `flowtract-fixture`.`mart`.`order_ids_seen`)
