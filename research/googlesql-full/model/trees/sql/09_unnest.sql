SELECT b.basket_id, i.sku, i.qty, off FROM `p.raw.baskets` b, UNNEST(b.items) AS i WITH OFFSET off
