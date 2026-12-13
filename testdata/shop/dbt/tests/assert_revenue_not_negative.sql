-- Unsupported: a singular data test.
SELECT order_date
FROM {{ ref('daily_revenue') }}
WHERE revenue_cents < 0
