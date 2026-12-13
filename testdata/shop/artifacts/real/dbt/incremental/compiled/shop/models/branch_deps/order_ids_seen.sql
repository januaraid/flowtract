


SELECT order_id FROM `flowtract-fixture`.`raw`.`order_events`
WHERE order_id NOT IN (SELECT order_id FROM `flowtract-fixture`.`mart`.`order_ids_seen`)
