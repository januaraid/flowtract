# Compiled SELECTs (target/compiled) per model: distinct texts and the cases that produced them

Line endings normalised; project id and dataset names replaced (see EVIDENCE.md). Texts are otherwise as dbt wrote them.


## x17fr_flag

cases: a1-compile-absent, a2-run-absent

```sql

SELECT k, v,
 'creation'  AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`
```

cases: b1-compile-present, b2-run-present

```sql

SELECT k, v,
 'incremental'  AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`
```

cases: c1-compile-fr-present, c2-run-fr-present, d1-compile-fr-absent, d2-run-fr-absent

```sql

SELECT k, v,
 'full_refresh_flag'  AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`
```


## x17fr_sfr

cases: a1-compile-absent, a2-run-absent

```sql

SELECT k, v,
 'creation'  AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`
```

cases: b1-compile-present, b2-run-present

```sql

SELECT k, v,
 'incremental'  AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`
```

cases: c1-compile-fr-present, c2-run-fr-present, d1-compile-fr-absent, d2-run-fr-absent

```sql

SELECT k, v,
 'should_full_refresh'  AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`
```


## x17fr_cfg_none

cases: a1-compile-absent, a2-run-absent

```sql

SELECT k, v,
  'False' AS flag_full_refresh,
  'False' AS should_full_refresh,
  'False' AS is_incremental,
 'creation'  AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`
```

cases: b1-compile-present, b2-run-present

```sql

SELECT k, v,
  'False' AS flag_full_refresh,
  'False' AS should_full_refresh,
  'True' AS is_incremental,
 'incremental'  AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`
```

cases: c1-compile-fr-present, c2-run-fr-present, d1-compile-fr-absent, d2-run-fr-absent

```sql

SELECT k, v,
  'True' AS flag_full_refresh,
  'True' AS should_full_refresh,
  'False' AS is_incremental,
 'full_refresh_flag'  AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`
```


## x17fr_cfg_false

cases: a1-compile-absent, a2-run-absent

```sql

SELECT k, v,
  'False' AS flag_full_refresh,
  'False' AS should_full_refresh,
  'False' AS is_incremental,
 'creation'  AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`
```

cases: b1-compile-present, b2-run-present

```sql

SELECT k, v,
  'False' AS flag_full_refresh,
  'False' AS should_full_refresh,
  'True' AS is_incremental,
 'incremental'  AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`
```

cases: c1-compile-fr-present, c2-run-fr-present

```sql

SELECT k, v,
  'True' AS flag_full_refresh,
  'False' AS should_full_refresh,
  'True' AS is_incremental,
 'full_refresh_flag'  AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`
```

cases: d1-compile-fr-absent, d2-run-fr-absent

```sql

SELECT k, v,
  'True' AS flag_full_refresh,
  'False' AS should_full_refresh,
  'False' AS is_incremental,
 'full_refresh_flag'  AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`
```


## x17fr_cfg_true

cases: a1-compile-absent, a2-run-absent, b1-compile-present, b2-run-present

```sql

SELECT k, v,
  'False' AS flag_full_refresh,
  'True' AS should_full_refresh,
  'False' AS is_incremental,
 'creation'  AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`
```

cases: c1-compile-fr-present, c2-run-fr-present, d1-compile-fr-absent, d2-run-fr-absent

```sql

SELECT k, v,
  'True' AS flag_full_refresh,
  'True' AS should_full_refresh,
  'False' AS is_incremental,
 'full_refresh_flag'  AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`
```


## x17fr_plain

cases: a1-compile-absent, a2-run-absent, c1-compile-fr-present, c2-run-fr-present, d1-compile-fr-absent, d2-run-fr-absent

```sql

SELECT k, v, 'plain' AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`
```

cases: b1-compile-present, b2-run-present

```sql

SELECT k, v, 'plain' AS branch
FROM `flowtract-fixture`.`probe_source`.`x17fr_src`

WHERE k >= (SELECT IFNULL(MAX(k), 0) FROM `flowtract-fixture`.`probe_dbt`.`x17fr_plain`)
```
