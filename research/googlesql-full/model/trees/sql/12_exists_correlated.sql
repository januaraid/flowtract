SELECT o.order_id FROM `p.raw.orders` o WHERE EXISTS (SELECT 1 FROM `p.raw.customers` c WHERE c.customer_id = o.customer_id)
