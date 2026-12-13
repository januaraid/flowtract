# h_fullrefresh - --full-refresh, including a protected table

Flags: `--full-refresh --actions x15df_app,x15df_mrg,x15df_prot,x15df_io,x15df_ops`

## x15df_app, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"h_fullrefresh"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_app` as 
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_io, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"h_fullrefresh"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_io` partition by d as 
SELECT id, d, v FROM `flowtract-fixture.probe_source.x15df_ev`
```


## x15df_mrg, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"h_fullrefresh"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_mrg` as 
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_ops, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"h_fullrefresh"}]`; priority INTERACTIVE; dml: `null`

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

## x15df_prot, task 0: job of type INSERT, state DONE

labels: `[{"key":"x15case","value":"h_fullrefresh"}]`; priority INTERACTIVE; dml: `{"inserted_row_count":1,"deleted_row_count":null,"updated_row_count":null}`

```sql
insert into `flowtract-fixture.probe_dataform.x15df_prot`
(`k`,`v`,`w`)
select `k`,`v`,`w`
from (
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`

) as insertions
```


