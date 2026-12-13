SELECT 'ä' LIKE ANY ('Ä%', 'ä%') AS a, 'a' IN UNNEST(['a', 'b']) AS b
