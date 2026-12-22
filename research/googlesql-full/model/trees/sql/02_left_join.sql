SELECT o.order_id, c.country FROM `p.raw.orders` o LEFT JOIN `p.raw.customers` c ON o.customer_id = c.customer_id AND c.country = 'JP'
