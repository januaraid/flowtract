-- Connectives with more than two operands
SELECT order_id FROM `p.raw.orders` WHERE customer_id IS NOT NULL AND amount > 0 AND status = 'paid'
