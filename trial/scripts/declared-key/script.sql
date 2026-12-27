CREATE TABLE IF NOT EXISTS `flowtract-fixture.mart.last_state` (order_id INT64, status STRING, PRIMARY KEY (order_id) NOT ENFORCED);

IF EXISTS (SELECT 1 FROM `flowtract-fixture.raw.orders` WHERE status = 'reset') THEN
  DELETE FROM `flowtract-fixture.mart.last_state` WHERE TRUE;
  INSERT INTO `flowtract-fixture.mart.last_state` (order_id, status)
  SELECT order_id, MAX(status) FROM `flowtract-fixture.raw.orders` GROUP BY order_id;
ELSE
  INSERT INTO `flowtract-fixture.mart.last_state` (order_id, status)
  SELECT order_id, MAX(status) FROM `flowtract-fixture.raw.orders` WHERE order_id NOT IN (SELECT order_id FROM `flowtract-fixture.mart.last_state` WHERE order_id IS NOT NULL) GROUP BY order_id;
END IF;
