# i_postfail - a failing post-operation; a failure inside a hand-written BEGIN TRANSACTION

Flags: `--actions x15df_postfail,x15df_op_txn` `--vars=shape=base,postfail=1`

## x15df_postfail, task 0: job of type SCRIPT, state DONE, error: Query error: x15 post-operation failure at [6:1]

labels: `[{"key":"x15case","value":"i_postfail"}]`; priority INTERACTIVE; dml: `null`

```sql
INSERT INTO `flowtract-fixture.probe_dataform.x15df_side` (tag, n) VALUES ('postfail_pre', 1);
create or replace table `flowtract-fixture.probe_dataform.x15df_postfail` as 


SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`;
SELECT ERROR('x15 post-operation failure')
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
3. `SELECT`; ERROR: x15 post-operation failure

   ```sql
   SELECT ERROR('x15 post-operation failure')
   ```

## x15df_op_txn, task 0: job of type SCRIPT, state DONE, error: Query error: x15 failure inside a transaction at [4:1]

labels: `[{"key":"x15case","value":"i_postfail"}]`; priority INTERACTIVE; dml: `null`

```sql
BEGIN TRANSACTION;
INSERT INTO `flowtract-fixture.probe_dataform.x15df_side` (tag, n) VALUES ('txn_inside', 1);
SELECT ERROR('x15 failure inside a transaction');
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
3. `SELECT`; in a transaction; ERROR: x15 failure inside a transaction

   ```sql
   SELECT ERROR('x15 failure inside a transaction')
   ```
4. `ROLLBACK_TRANSACTION`; in a transaction

   ```sql
   ROLLBACK;
   ```

