# k_after - a passing assertion; a just-in-time compiled action

Flags: `--actions x15df_tbl,x15df_assert,x15df_after_assert,x15df_jit`

## x15df_jit, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"k_after"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_jit` as SELECT k, '[{"fields":{"f":{"listValue":{"values":[{"structValue":{"fields":{"v":{"stringValue":"2"}}}}]}}}}]' AS seen_at_jit_time FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_tbl, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"k_after"},{"key":"probe","value":"x15"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_tbl` as 
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_assert, task 0: job of type CREATE_VIEW, state DONE

labels: `[{"key":"x15case","value":"k_after"}]`; priority INTERACTIVE; dml: `null`

```sql
      create or replace view `flowtract-fixture.probe_dataform.x15df_assert` as 
SELECT * FROM `flowtract-fixture.probe_dataform.x15df_tbl` WHERE w < 0
```


## x15df_assert, task 1: job of type SELECT, state DONE

labels: `[{"key":"x15case","value":"k_after"}]`; priority INTERACTIVE; dml: `null`

```sql
select sum(1) as row_count from `flowtract-fixture.probe_dataform.x15df_assert`
```


## x15df_after_assert, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"k_after"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_after_assert` as 
SELECT k, v FROM `flowtract-fixture.probe_dataform.x15df_tbl`
```


