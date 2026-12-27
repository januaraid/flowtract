CREATE OR REPLACE TABLE `flowtract-fixture.mart.marks` (order_id INT64, mark STRING);

FOR r IN (SELECT status FROM UNNEST(['paid', 'shipped']) AS status) DO
  INSERT INTO `flowtract-fixture.mart.marks` (order_id, mark) SELECT order_id, r.status FROM `flowtract-fixture.raw.orders` WHERE status = r.status;
END FOR;

FOR r IN (SELECT least FROM UNNEST([10000, 50000]) AS least) DO
  INSERT INTO `flowtract-fixture.mart.marks` (order_id, mark) SELECT order_id, 'large' FROM `flowtract-fixture.raw.orders` WHERE amount_cents >= r.least;
END FOR;
