# h_override - --full-refresh --override-protected on the protected table

Flags: `--full-refresh --override-protected --actions x15df_prot`

## x15df_prot, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"h_override"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_prot` as 
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


