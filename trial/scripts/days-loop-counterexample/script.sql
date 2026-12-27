CREATE TABLE IF NOT EXISTS `flowtract-fixture.mart.daily_sales` (ordered_on DATE, order_id INT64, amount_cents INT64);

FOR d IN (SELECT day FROM UNNEST([DATE '2026-12-01', DATE '2026-12-02', DATE '2026-12-03']) AS day) DO
  DELETE FROM `flowtract-fixture.mart.daily_sales` WHERE ordered_on < d.day;
  INSERT INTO `flowtract-fixture.mart.daily_sales` (ordered_on, order_id, amount_cents)
  SELECT ordered_on, order_id, amount_cents FROM `flowtract-fixture.raw.orders` WHERE ordered_on = d.day;
END FOR;
