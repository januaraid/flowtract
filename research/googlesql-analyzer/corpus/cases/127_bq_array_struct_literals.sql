SELECT [1, 2, 3] AS a, STRUCT(1 AS x, 'a' AS y) AS s, ARRAY<STRING>['a'] AS t, [1, 2.5] AS m, [1, 2, 3][OFFSET(0)] AS first, [1, 2][SAFE_OFFSET(5)] AS missing
