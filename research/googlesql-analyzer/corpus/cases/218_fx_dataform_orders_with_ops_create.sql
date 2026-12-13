SELECT
  order_id,
  customer_id,
  amount_cents
FROM `flowtract-fixture.raw.orders`
WHERE cutoff < amount_cents
