SELECT b.basket_id, t FROM `p.raw.baskets` b LEFT JOIN UNNEST(b.tags) AS t
