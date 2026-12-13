# a_absent - targets absent (x15df_swap_t / x15df_swap_i exist as views, x15df_swap_v as a table); source S1

Flags: `--actions x15df_*`

## x15df_app, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_app` as 
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_builtin, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_builtin` as 
SELECT k, v FROM `flowtract-fixture.probe_source.x15df_src` WHERE k IS NOT NULL
```


## x15df_io, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_io` partition by d as 
SELECT id, d, v FROM `flowtract-fixture.probe_source.x15df_ev`
```


## x15df_js, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_js` as SELECT k, UPPER(v) AS v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_mrg, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_mrg` as 
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_mv, task 0: job of type CREATE_MATERIALIZED_VIEW, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace materialized view `flowtract-fixture.probe_dataform.x15df_mv` as 
SELECT k, COUNT(*) AS n FROM `flowtract-fixture.probe_source.x15df_src` GROUP BY k
```


## x15df_ord, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_ord` as 
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_prot, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_prot` as 
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_sc_extend, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_sc_extend` as 
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_sc_fail, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_sc_fail` as 
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_sc_ignore, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_sc_ignore` as 
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_sc_sync, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_sc_sync` as 
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_scm_sync, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_scm_sync` as 
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_swap_i, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
drop view if exists `flowtract-fixture.probe_dataform.x15df_swap_i`;
create or replace table `flowtract-fixture.probe_dataform.x15df_swap_i` as 
SELECT k, v FROM `flowtract-fixture.probe_source.x15df_src`
```

Child jobs (what the script executed, in order of creation):

1. `DROP_VIEW`

   ```sql
   drop view if exists `flowtract-fixture.probe_dataform.x15df_swap_i`
   ```
2. `CREATE_TABLE_AS_SELECT`

   ```sql
   create or replace table `flowtract-fixture.probe_dataform.x15df_swap_i` as 
   SELECT k, v FROM `flowtract-fixture.probe_source.x15df_src`
   ```

## x15df_swap_t, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
drop view if exists `flowtract-fixture.probe_dataform.x15df_swap_t`;
create or replace table `flowtract-fixture.probe_dataform.x15df_swap_t` as 
SELECT k, v FROM `flowtract-fixture.probe_source.x15df_src`
```

Child jobs (what the script executed, in order of creation):

1. `DROP_VIEW`

   ```sql
   drop view if exists `flowtract-fixture.probe_dataform.x15df_swap_t`
   ```
2. `CREATE_TABLE_AS_SELECT`

   ```sql
   create or replace table `flowtract-fixture.probe_dataform.x15df_swap_t` as 
   SELECT k, v FROM `flowtract-fixture.probe_source.x15df_src`
   ```

## x15df_swap_v, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
drop table if exists `flowtract-fixture.probe_dataform.x15df_swap_v`;
create or replace view `flowtract-fixture.probe_dataform.x15df_swap_v` as 
SELECT k, v FROM `flowtract-fixture.probe_source.x15df_src`
```

Child jobs (what the script executed, in order of creation):

1. `DROP_TABLE`

   ```sql
   drop table if exists `flowtract-fixture.probe_dataform.x15df_swap_v`
   ```
2. `CREATE_VIEW`

   ```sql
   create or replace view `flowtract-fixture.probe_dataform.x15df_swap_v` as 
   SELECT k, v FROM `flowtract-fixture.probe_source.x15df_src`
   ```

## x15df_tbl, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"a_absent"},{"key":"probe","value":"x15"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_tbl` as 
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_dyn_out, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
DECLARE x15_exists INT64 DEFAULT (
  SELECT COUNT(*) FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.TABLES`
  WHERE table_name = 'x15df_dyn_out');
IF x15_exists = 0 THEN
  EXECUTE IMMEDIATE """CREATE TABLE `flowtract-fixture.probe_dataform.x15df_dyn_out` AS SELECT 1 AS gen, 'created' AS how""";
ELSE
  EXECUTE IMMEDIATE FORMAT("""INSERT INTO `flowtract-fixture.probe_dataform.x15df_dyn_out` (gen, how) SELECT MAX(gen) + 1, '%s' FROM `flowtract-fixture.probe_dataform.x15df_dyn_out`""", 'appended');
END IF;
```

Child jobs (what the script executed, in order of creation):

1. `SELECT`

   ```sql
   SELECT STRUCT<INT64>((
     SELECT COUNT(*) FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.TABLES`
     WHERE table_name = 'x15df_dyn_out')).*;
   ```
2. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE TABLE `flowtract-fixture.probe_dataform.x15df_dyn_out` AS SELECT 1 AS gen, 'created' AS how
   ```

## x15df_op_merge, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
CREATE TABLE IF NOT EXISTS `flowtract-fixture.probe_dataform.x15df_op_merge` (k INT64, v STRING, w INT64);
MERGE `flowtract-fixture.probe_dataform.x15df_op_merge` T
USING (
  SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
  WHERE k IS NOT NULL
  QUALIFY ROW_NUMBER() OVER (PARTITION BY k ORDER BY w DESC, v DESC) = 1
) S
ON T.k = S.k
WHEN MATCHED AND S.w > T.w THEN UPDATE SET v = S.v, w = S.w
WHEN NOT MATCHED BY TARGET THEN INSERT (k, v, w) VALUES (S.k, S.v, S.w)
```

Child jobs (what the script executed, in order of creation):

1. `CREATE_TABLE`

   ```sql
   CREATE TABLE IF NOT EXISTS `flowtract-fixture.probe_dataform.x15df_op_merge` (k INT64, v STRING, w INT64)
   ```
2. `MERGE`; dml `{"inserted_row_count":2,"deleted_row_count":0,"updated_row_count":0}`

   ```sql
   MERGE `flowtract-fixture.probe_dataform.x15df_op_merge` T
   USING (
     SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
     WHERE k IS NOT NULL
     QUALIFY ROW_NUMBER() OVER (PARTITION BY k ORDER BY w DESC, v DESC) = 1
   ) S
   ON T.k = S.k
   WHEN MATCHED AND S.w > T.w THEN UPDATE SET v = S.v, w = S.w
   WHEN NOT MATCHED BY TARGET THEN INSERT (k, v, w) VALUES (S.k, S.v, S.w)
   ```

## x15df_side, task 0: job of type CREATE_TABLE, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
CREATE TABLE IF NOT EXISTS `flowtract-fixture.probe_dataform.x15df_side` (tag STRING, n INT64)
```


## x15df_ops, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
DECLARE x15_mode STRING DEFAULT 'creation';
INSERT INTO `flowtract-fixture.probe_dataform.x15df_side` (tag, n) VALUES (CONCAT('ops_pre_', x15_mode), 1);
create or replace table `flowtract-fixture.probe_dataform.x15df_ops` as 


SELECT k, v, w, x15_mode AS mode FROM `flowtract-fixture.probe_source.x15df_src`;
INSERT INTO `flowtract-fixture.probe_dataform.x15df_side` (tag, n) SELECT CONCAT('ops_post_', x15_mode), COUNT(*) FROM `flowtract-fixture.probe_dataform.x15df_ops`
```

Child jobs (what the script executed, in order of creation):

1. `INSERT`; dml `{"inserted_row_count":1,"deleted_row_count":null,"updated_row_count":null}`

   ```sql
   INSERT INTO `flowtract-fixture.probe_dataform.x15df_side` (tag, n) VALUES (CONCAT('ops_pre_', x15_mode), 1)
   ```
2. `CREATE_TABLE_AS_SELECT`

   ```sql
   create or replace table `flowtract-fixture.probe_dataform.x15df_ops` as 
   
   
   SELECT k, v, w, x15_mode AS mode FROM `flowtract-fixture.probe_source.x15df_src`
   ```
3. `INSERT`; dml `{"inserted_row_count":1,"deleted_row_count":null,"updated_row_count":null}`

   ```sql
   INSERT INTO `flowtract-fixture.probe_dataform.x15df_side` (tag, n) SELECT CONCAT('ops_post_', x15_mode), COUNT(*) FROM `flowtract-fixture.probe_dataform.x15df_ops`
   ```

## x15df_postfail, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
INSERT INTO `flowtract-fixture.probe_dataform.x15df_side` (tag, n) VALUES ('postfail_pre', 1);
create or replace table `flowtract-fixture.probe_dataform.x15df_postfail` as 


SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`;
SELECT 1
```

Child jobs (what the script executed, in order of creation):

1. `INSERT`; dml `{"inserted_row_count":1,"deleted_row_count":null,"updated_row_count":null}`

   ```sql
   INSERT INTO `flowtract-fixture.probe_dataform.x15df_side` (tag, n) VALUES ('postfail_pre', 1)
   ```
2. `CREATE_TABLE_AS_SELECT`

   ```sql
   create or replace table `flowtract-fixture.probe_dataform.x15df_postfail` as 
   
   
   SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
   ```
3. `SELECT`

   ```sql
   SELECT 1
   ```

## x15df_op_txn, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
BEGIN TRANSACTION;
INSERT INTO `flowtract-fixture.probe_dataform.x15df_side` (tag, n) VALUES ('txn_inside', 1);

COMMIT TRANSACTION;
```

Child jobs (what the script executed, in order of creation):

1. `BEGIN_TRANSACTION`; in a transaction

   ```sql
   BEGIN TRANSACTION
   ```
2. `INSERT`; dml `{"inserted_row_count":1,"deleted_row_count":null,"updated_row_count":null}`; in a transaction

   ```sql
   INSERT INTO `flowtract-fixture.probe_dataform.x15df_side` (tag, n) VALUES ('txn_inside', 1)
   ```
3. `COMMIT_TRANSACTION`; in a transaction

   ```sql
   COMMIT TRANSACTION
   ```

## x15df_view, task 0: job of type CREATE_VIEW, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace view `flowtract-fixture.probe_dataform.x15df_view` as 
SELECT k, v FROM `flowtract-fixture.probe_dataform.x15df_tbl` WHERE k IS NOT NULL
```


## x15df_op_out, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_op_out` AS SELECT k, v FROM `flowtract-fixture.probe_dataform.x15df_tbl`
```


## x15df_op_write, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
INSERT INTO `flowtract-fixture.probe_dataform.x15df_tbl` (k, v, w) VALUES (999, 'written by another action', 0);
UPDATE `flowtract-fixture.probe_dataform.x15df_tbl` SET w = w + 1 WHERE k = 999
```

Child jobs (what the script executed, in order of creation):

1. `INSERT`; dml `{"inserted_row_count":1,"deleted_row_count":null,"updated_row_count":null}`

   ```sql
   INSERT INTO `flowtract-fixture.probe_dataform.x15df_tbl` (k, v, w) VALUES (999, 'written by another action', 0)
   ```
2. `UPDATE`; dml `{"inserted_row_count":null,"deleted_row_count":null,"updated_row_count":1}`

   ```sql
   UPDATE `flowtract-fixture.probe_dataform.x15df_tbl` SET w = w + 1 WHERE k = 999
   ```

## x15df_assert, task 0: job of type CREATE_VIEW, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
      create or replace view `flowtract-fixture.probe_dataform.x15df_assert` as 
SELECT * FROM `flowtract-fixture.probe_dataform.x15df_tbl` WHERE w < 0
```


## x15df_assert, task 1: job of type SELECT, state DONE

labels: `[{"key":"x15case","value":"a_absent"}]`; priority INTERACTIVE; dml: `null`

```sql
select sum(1) as row_count from `flowtract-fixture.probe_dataform.x15df_assert`
```


