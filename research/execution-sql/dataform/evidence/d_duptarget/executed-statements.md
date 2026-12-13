# d_duptarget - the target holds the key 3 twice (second row inserted by hand)

Flags: `--actions x15df_mrg`

## x15df_mrg, task 0: job of type MERGE, state DONE

labels: `[{"key":"x15case","value":"d_duptarget"}]`; priority INTERACTIVE; dml: `{"inserted_row_count":1,"deleted_row_count":0,"updated_row_count":3}`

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


