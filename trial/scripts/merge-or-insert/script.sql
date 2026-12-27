CREATE TABLE IF NOT EXISTS `flowtract-fixture.mart.order_state` (order_id INT64, status STRING, amount_cents INT64);

IF EXISTS (SELECT 1 FROM `flowtract-fixture.mart.order_state`) THEN
  MERGE `flowtract-fixture.mart.order_state` AS T
  USING (SELECT order_id, MAX(status) AS status, MAX(amount_cents) AS amount_cents FROM `flowtract-fixture.raw.orders` GROUP BY order_id) AS S
  ON T.order_id = S.order_id
  WHEN MATCHED THEN UPDATE SET status = S.status, amount_cents = S.amount_cents
  WHEN NOT MATCHED THEN INSERT (order_id, status, amount_cents) VALUES (S.order_id, S.status, S.amount_cents);
ELSE
  INSERT INTO `flowtract-fixture.mart.order_state` (order_id, status, amount_cents)
  SELECT order_id, MAX(status) AS status, MAX(amount_cents) AS amount_cents FROM `flowtract-fixture.raw.orders` GROUP BY order_id;
END IF;
