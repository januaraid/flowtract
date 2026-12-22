SELECT order_id, amount FROM `p.raw.orders` WHERE TRUE QUALIFY ROW_NUMBER() OVER (PARTITION BY order_id ORDER BY updated_at DESC) = 1
