# j_assert - a failing assertion and an action that depends on it

Flags: `--actions x15df_tbl --include-dependents`

## x15df_tbl, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"j_assert"},{"key":"probe","value":"x15"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_tbl` as 
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_view, task 0: job of type CREATE_VIEW, state DONE

labels: `[{"key":"x15case","value":"j_assert"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace view `flowtract-fixture.probe_dataform.x15df_view` as 
SELECT k, v FROM `flowtract-fixture.probe_dataform.x15df_tbl` WHERE k IS NOT NULL
```


## x15df_op_out, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"j_assert"}]`; priority INTERACTIVE; dml: `null`

```sql
CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_op_out` AS SELECT k, v FROM `flowtract-fixture.probe_dataform.x15df_tbl`
```


## x15df_op_write, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"j_assert"}]`; priority INTERACTIVE; dml: `null`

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

labels: `[{"key":"x15case","value":"j_assert"}]`; priority INTERACTIVE; dml: `null`

```sql
      create or replace view `flowtract-fixture.probe_dataform.x15df_assert` as 
SELECT * FROM `flowtract-fixture.probe_dataform.x15df_tbl` WHERE w < 0
```


## x15df_assert, task 1: job of type SELECT, state DONE

labels: `[{"key":"x15case","value":"j_assert"}]`; priority INTERACTIVE; dml: `null`

```sql
select sum(1) as row_count from `flowtract-fixture.probe_dataform.x15df_assert`
```


