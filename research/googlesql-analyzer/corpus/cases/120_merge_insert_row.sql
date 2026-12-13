MERGE INTO `flowtract-fixture.mart.order_ids_seen` AS T USING (SELECT order_id FROM `flowtract-fixture.raw.orders`) AS S ON T.order_id = S.order_id WHEN NOT MATCHED THEN INSERT ROW
