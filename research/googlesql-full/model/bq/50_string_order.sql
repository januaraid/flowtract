WITH t AS (SELECT * FROM UNNEST(ARRAY<STRUCT<a STRING, b STRING>>[STRUCT<a STRING, b STRING>('a', 'B'),
    STRUCT<a STRING, b STRING>('', 'a'),
    STRUCT<a STRING, b STRING>('é', 'z'),
    STRUCT<a STRING, b STRING>('～', '😀'),
    STRUCT<a STRING, b STRING>('ab', 'abc'),
    STRUCT<a STRING, b STRING>(NULL, 'a')]))
SELECT a, b, a < b AS lt, a = b AS eq FROM t
