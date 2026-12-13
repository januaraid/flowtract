# e_dupsource - the source holds the key 2 twice

Flags: `--actions x15df_app,x15df_mrg,x15df_js,x15df_ord`

## x15df_app, task 0: job of type INSERT, state DONE

labels: `[{"key":"x15case","value":"e_dupsource"}]`; priority INTERACTIVE; dml: `{"inserted_row_count":2,"deleted_row_count":null,"updated_row_count":null}`

```sql
insert into `flowtract-fixture.probe_dataform.x15df_app`
(`k`,`v`,`w`)
select `k`,`v`,`w`
from (
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
WHERE k IS NOT NULL OR k IS NULL

) as insertions
```


## x15df_js, task 0: job of type MERGE, state DONE, error: UPDATE/MERGE must match at most one source row for each target row

labels: `[{"key":"x15case","value":"e_dupsource"}]`; priority INTERACTIVE; dml: `{"inserted_row_count":null,"deleted_row_count":null,"updated_row_count":null}`

```sql
merge `flowtract-fixture.probe_dataform.x15df_js` DATAFORM_DEST
using (SELECT k, UPPER(v) AS v, w FROM `flowtract-fixture.probe_source.x15df_src` WHERE k > 0
) DATAFORM_SOURCE
on DATAFORM_DEST.k = DATAFORM_SOURCE.k 

when matched then
  update set `k` = DATAFORM_SOURCE.`k`,`v` = DATAFORM_SOURCE.`v`,`w` = DATAFORM_SOURCE.`w`
when not matched then
  insert (`k`,`v`,`w`) values (`k`,`v`,`w`)
```


## x15df_mrg, task 0: job of type MERGE, state DONE, error: UPDATE/MERGE must match at most one source row for each target row

labels: `[{"key":"x15case","value":"e_dupsource"}]`; priority INTERACTIVE; dml: `{"inserted_row_count":null,"deleted_row_count":null,"updated_row_count":null}`

```sql
merge `flowtract-fixture.probe_dataform.x15df_mrg` DATAFORM_DEST
using (
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`

) DATAFORM_SOURCE
on DATAFORM_DEST.k = DATAFORM_SOURCE.k 

when matched then
  update set `k` = DATAFORM_SOURCE.`k`,`v` = DATAFORM_SOURCE.`v`,`w` = DATAFORM_SOURCE.`w`
when not matched then
  insert (`k`,`v`,`w`) values (`k`,`v`,`w`)
```


## x15df_ord, task 0: job of type MERGE, state DONE, error: UPDATE/MERGE must match at most one source row for each target row

labels: `[{"key":"x15case","value":"e_dupsource"}]`; priority INTERACTIVE; dml: `{"inserted_row_count":null,"deleted_row_count":null,"updated_row_count":null}`

```sql
merge `flowtract-fixture.probe_dataform.x15df_ord` DATAFORM_DEST
using (
SELECT w, v, k FROM `flowtract-fixture.probe_source.x15df_src`

) DATAFORM_SOURCE
on DATAFORM_DEST.k = DATAFORM_SOURCE.k 

when matched then
  update set `k` = DATAFORM_SOURCE.`k`,`v` = DATAFORM_SOURCE.`v`,`w` = DATAFORM_SOURCE.`w`
when not matched then
  insert (`k`,`v`,`w`) values (`k`,`v`,`w`)
```


