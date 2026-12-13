SELECT
  event_id,
  order_id,
  occurred_at
FROM `flowtract-fixture.raw.order_events`
WHERE occurred_at > watermark
