SELECT customer_id, o.amount FROM `p.raw.orders` o RIGHT JOIN `p.raw.customers` c USING (customer_id)
