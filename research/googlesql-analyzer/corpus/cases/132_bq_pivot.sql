SELECT * FROM (SELECT order_id, event_type, event_id FROM `flowtract-fixture.raw.order_events`) PIVOT (COUNT(event_id) AS n FOR event_type IN ('shipped', 'paid'))
