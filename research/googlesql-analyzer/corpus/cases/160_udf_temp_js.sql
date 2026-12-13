CREATE TEMP FUNCTION js_len(s STRING) RETURNS INT64 LANGUAGE js AS r"""return s === null ? null : s.length;""";
SELECT js_len(country) AS n FROM `flowtract-fixture.raw.customers`
