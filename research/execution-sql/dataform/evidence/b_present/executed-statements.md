# b_present - all targets present; source S2 with a NULL key; INSERT_OVERWRITE incremental run

Flags: `--actions x15df_*`

## x15df_app, task 0: job of type INSERT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `{"inserted_row_count":3,"deleted_row_count":null,"updated_row_count":null}`

```sql
insert into `flowtract-fixture.probe_dataform.x15df_app`
(`k`,`v`,`w`)
select `k`,`v`,`w`
from (
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
WHERE k IS NOT NULL OR k IS NULL

) as insertions
```


## x15df_builtin, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_builtin` as 
SELECT k, v FROM `flowtract-fixture.probe_source.x15df_src` WHERE k IS NOT NULL
```


## x15df_io, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

```sql
CREATE OR REPLACE TEMP TABLE `staging_table_temp_3d5dbbcaae906654` AS (
  
SELECT id, d, v FROM `flowtract-fixture.probe_source.x15df_ev`

);

BEGIN
  DECLARE dataform_partitions_for_replacement DEFAULT (
    ARRAY(
      SELECT DISTINCT d
      FROM `staging_table_temp_3d5dbbcaae906654`
      WHERE d IS NOT NULL
    )
  );

  MERGE `flowtract-fixture.probe_dataform.x15df_io` DATAFORM_DEST
  USING `staging_table_temp_3d5dbbcaae906654` DATAFORM_SOURCE
  ON FALSE
  WHEN NOT MATCHED BY SOURCE AND d IN UNNEST(dataform_partitions_for_replacement) 
  
  THEN
    DELETE
  WHEN NOT MATCHED BY TARGET THEN
    INSERT (`id`,`d`,`v`) VALUES (`id`,`d`,`v`);
END;

-- Cleanup staging table
DROP TABLE IF EXISTS `staging_table_temp_3d5dbbcaae906654`;
```

Child jobs (what the script executed, in order of creation):

1. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TEMP TABLE `staging_table_temp_3d5dbbcaae906654` AS (
     
   SELECT id, d, v FROM `flowtract-fixture.probe_source.x15df_ev`
   
   )
   ```
2. `SELECT`

   ```sql
   SELECT ARRAY(
         SELECT DISTINCT d
         FROM `staging_table_temp_3d5dbbcaae906654`
         WHERE d IS NOT NULL
       )
   ```
3. `MERGE`; dml `{"inserted_row_count":3,"deleted_row_count":1,"updated_row_count":0}`

   ```sql
   MERGE `flowtract-fixture.probe_dataform.x15df_io` DATAFORM_DEST
     USING `staging_table_temp_3d5dbbcaae906654` DATAFORM_SOURCE
     ON FALSE
     WHEN NOT MATCHED BY SOURCE AND d IN UNNEST(dataform_partitions_for_replacement) 
     
     THEN
       DELETE
     WHEN NOT MATCHED BY TARGET THEN
       INSERT (`id`,`d`,`v`) VALUES (`id`,`d`,`v`)
   ```
4. `DROP_TABLE`

   ```sql
   DROP TABLE IF EXISTS `staging_table_temp_3d5dbbcaae906654`
   ```

## x15df_jit, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_jit` as SELECT k, '[{"fields":{"f":{"listValue":{"values":[{"structValue":{"fields":{"v":{"stringValue":"3"}}}}]}}}}]' AS seen_at_jit_time FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_js, task 0: job of type MERGE, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `{"inserted_row_count":1,"deleted_row_count":0,"updated_row_count":1}`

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


## x15df_mrg, task 0: job of type MERGE, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `{"inserted_row_count":2,"deleted_row_count":0,"updated_row_count":1}`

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


## x15df_mv, task 0: job of type CREATE_MATERIALIZED_VIEW, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace materialized view `flowtract-fixture.probe_dataform.x15df_mv` as 
SELECT k, COUNT(*) AS n FROM `flowtract-fixture.probe_source.x15df_src` GROUP BY k
```


## x15df_ord, task 0: job of type MERGE, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `{"inserted_row_count":2,"deleted_row_count":0,"updated_row_count":1}`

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


## x15df_prot, task 0: job of type INSERT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `{"inserted_row_count":3,"deleted_row_count":null,"updated_row_count":null}`

```sql
insert into `flowtract-fixture.probe_dataform.x15df_prot`
(`k`,`v`,`w`)
select `k`,`v`,`w`
from (
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`

) as insertions
```


## x15df_sc_extend, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

```sql
BEGIN

-- Declare variables for schema comparison and strategy execution.
DECLARE dataform_columns ARRAY<STRING>;
DECLARE dataform_columns_list STRING;
DECLARE dataform_temp_table_columns ARRAY<STRUCT<column_name STRING, data_type STRING>>;
DECLARE dataform_columns_added ARRAY<STRUCT<column_name STRING, data_type STRING>>;
DECLARE dataform_columns_removed ARRAY<STRING>;


-- Create empty table to extract schema of new query.
CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_sc_extend_df_temp_7771db990bec4961_empty` AS (
  SELECT * FROM (
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`

) AS insertions LIMIT 0
);


-- Compare schemas
SET dataform_columns = (
  SELECT IFNULL(ARRAY_AGG(DISTINCT column_name), [])
  FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.COLUMNS`
  WHERE table_name = 'x15df_sc_extend'
);

SET dataform_temp_table_columns = (
  SELECT IFNULL(ARRAY_AGG(STRUCT(column_name, data_type)), [])
  FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.COLUMNS`
  WHERE table_name = 'x15df_sc_extend_df_temp_7771db990bec4961_empty'
);

SET dataform_columns_added = (
  SELECT IFNULL(ARRAY_AGG(column_info), [])
  FROM UNNEST(dataform_temp_table_columns) AS column_info
  WHERE column_info.column_name NOT IN UNNEST(dataform_columns)
);
SET dataform_columns_removed = (
  SELECT IFNULL(ARRAY_AGG(column_name), [])
  FROM UNNEST(dataform_columns) AS column_name
  WHERE column_name NOT IN (SELECT col.column_name FROM UNNEST(dataform_temp_table_columns) AS col)
);


-- Cleanup empty temp table
DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_extend_df_temp_7771db990bec4961_empty`;
    


-- Validate schema change strategy (EXTEND).
IF ARRAY_LENGTH(dataform_columns_removed) > 0 THEN
  RAISE USING MESSAGE = FORMAT(
    "Column removals are not allowed when on_schema_change = 'EXTEND'. Removed columns: %T",
    dataform_columns_removed
  );
END IF;

CREATE OR REPLACE TEMP TABLE `staging_table_temp_f20fe5479b846f25` AS (
  
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`

);

-- Apply schema changes (EXTEND).
IF ARRAY_LENGTH(dataform_columns_added) > 0 THEN
  EXECUTE IMMEDIATE (
    "ALTER TABLE `flowtract-fixture.probe_dataform.x15df_sc_extend` " ||
    (
      SELECT STRING_AGG(FORMAT("ADD COLUMN IF NOT EXISTS `%s` %s", column_info.column_name, column_info.data_type), ", ")
      FROM UNNEST(dataform_columns_added) AS column_info
    )
  );
END IF;

-- Prepare dynamic column lists for DML.
SET dataform_columns_list = (
  SELECT STRING_AGG(FORMAT("`%s`", column_info.column_name), ", ")
  FROM UNNEST(dataform_temp_table_columns) AS column_info
);

EXECUTE IMMEDIATE ("""	
insert into `flowtract-fixture.probe_dataform.x15df_sc_extend`
(""" || dataform_columns_list || """)
select """ || dataform_columns_list || """
from `staging_table_temp_f20fe5479b846f25`""");

-- Cleanup staging table
DROP TABLE IF EXISTS `staging_table_temp_f20fe5479b846f25`;
EXCEPTION WHEN ERROR THEN
  DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_extend_df_temp_7771db990bec4961_empty`;
  RAISE;
END;
```

Child jobs (what the script executed, in order of creation):

1. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_sc_extend_df_temp_7771db990bec4961_empty` AS (
     SELECT * FROM (
   SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
   
   ) AS insertions LIMIT 0
   )
   ```
2. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRING>>((
     SELECT IFNULL(ARRAY_AGG(DISTINCT column_name), [])
     FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.COLUMNS`
     WHERE table_name = 'x15df_sc_extend'
   )).*;
   ```
3. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRUCT<column_name STRING, data_type STRING>>>((
     SELECT IFNULL(ARRAY_AGG(STRUCT(column_name, data_type)), [])
     FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.COLUMNS`
     WHERE table_name = 'x15df_sc_extend_df_temp_7771db990bec4961_empty'
   )).*;
   ```
4. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRUCT<column_name STRING, data_type STRING>>>((
     SELECT IFNULL(ARRAY_AGG(column_info), [])
     FROM UNNEST(dataform_temp_table_columns) AS column_info
     WHERE column_info.column_name NOT IN UNNEST(dataform_columns)
   )).*;
   ```
5. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRING>>((
     SELECT IFNULL(ARRAY_AGG(column_name), [])
     FROM UNNEST(dataform_columns) AS column_name
     WHERE column_name NOT IN (SELECT col.column_name FROM UNNEST(dataform_temp_table_columns) AS col)
   )).*;
   ```
6. `DROP_TABLE`

   ```sql
   DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_extend_df_temp_7771db990bec4961_empty`
   ```
7. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TEMP TABLE `staging_table_temp_f20fe5479b846f25` AS (
     
   SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
   
   )
   ```
8. `SELECT`

   ```sql
   SELECT STRUCT<STRING>((
     SELECT STRING_AGG(FORMAT("`%s`", column_info.column_name), ", ")
     FROM UNNEST(dataform_temp_table_columns) AS column_info
   )).*;
   ```
9. `INSERT`; dml `{"inserted_row_count":3,"deleted_row_count":null,"updated_row_count":null}`

   ```sql
   insert into `flowtract-fixture.probe_dataform.x15df_sc_extend`
   (`k`, `v`, `w`)
   select `k`, `v`, `w`
   from `staging_table_temp_f20fe5479b846f25`
   ```
10. `DROP_TABLE`

   ```sql
   DROP TABLE IF EXISTS `staging_table_temp_f20fe5479b846f25`
   ```

## x15df_sc_fail, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

```sql
BEGIN

-- Declare variables for schema comparison and strategy execution.
DECLARE dataform_columns ARRAY<STRING>;
DECLARE dataform_columns_list STRING;
DECLARE dataform_temp_table_columns ARRAY<STRUCT<column_name STRING, data_type STRING>>;
DECLARE dataform_columns_added ARRAY<STRUCT<column_name STRING, data_type STRING>>;
DECLARE dataform_columns_removed ARRAY<STRING>;


-- Create empty table to extract schema of new query.
CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_sc_fail_df_temp_4a0cd8e6bf54aa45_empty` AS (
  SELECT * FROM (
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`

) AS insertions LIMIT 0
);


-- Compare schemas
SET dataform_columns = (
  SELECT IFNULL(ARRAY_AGG(DISTINCT column_name), [])
  FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.COLUMNS`
  WHERE table_name = 'x15df_sc_fail'
);

SET dataform_temp_table_columns = (
  SELECT IFNULL(ARRAY_AGG(STRUCT(column_name, data_type)), [])
  FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.COLUMNS`
  WHERE table_name = 'x15df_sc_fail_df_temp_4a0cd8e6bf54aa45_empty'
);

SET dataform_columns_added = (
  SELECT IFNULL(ARRAY_AGG(column_info), [])
  FROM UNNEST(dataform_temp_table_columns) AS column_info
  WHERE column_info.column_name NOT IN UNNEST(dataform_columns)
);
SET dataform_columns_removed = (
  SELECT IFNULL(ARRAY_AGG(column_name), [])
  FROM UNNEST(dataform_columns) AS column_name
  WHERE column_name NOT IN (SELECT col.column_name FROM UNNEST(dataform_temp_table_columns) AS col)
);


-- Cleanup empty temp table
DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_fail_df_temp_4a0cd8e6bf54aa45_empty`;
    


-- Validate schema change strategy (FAIL).
IF ARRAY_LENGTH(dataform_columns_added) > 0 OR ARRAY_LENGTH(dataform_columns_removed) > 0 THEN
  RAISE USING MESSAGE = FORMAT(
    "Schema mismatch defined by on_schema_change = 'FAIL'. Added columns: %T, removed columns: %T",
    dataform_columns_added,
    dataform_columns_removed
  );
END IF;

CREATE OR REPLACE TEMP TABLE `staging_table_temp_4fd1d869460d0054` AS (
  
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`

);

-- Prepare dynamic column lists for DML.
SET dataform_columns_list = (
  SELECT STRING_AGG(FORMAT("`%s`", column_info.column_name), ", ")
  FROM UNNEST(dataform_temp_table_columns) AS column_info
);

EXECUTE IMMEDIATE ("""	
insert into `flowtract-fixture.probe_dataform.x15df_sc_fail`
(""" || dataform_columns_list || """)
select """ || dataform_columns_list || """
from `staging_table_temp_4fd1d869460d0054`""");

-- Cleanup staging table
DROP TABLE IF EXISTS `staging_table_temp_4fd1d869460d0054`;
EXCEPTION WHEN ERROR THEN
  DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_fail_df_temp_4a0cd8e6bf54aa45_empty`;
  RAISE;
END;
```

Child jobs (what the script executed, in order of creation):

1. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_sc_fail_df_temp_4a0cd8e6bf54aa45_empty` AS (
     SELECT * FROM (
   SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
   
   ) AS insertions LIMIT 0
   )
   ```
2. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRING>>((
     SELECT IFNULL(ARRAY_AGG(DISTINCT column_name), [])
     FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.COLUMNS`
     WHERE table_name = 'x15df_sc_fail'
   )).*;
   ```
3. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRUCT<column_name STRING, data_type STRING>>>((
     SELECT IFNULL(ARRAY_AGG(STRUCT(column_name, data_type)), [])
     FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.COLUMNS`
     WHERE table_name = 'x15df_sc_fail_df_temp_4a0cd8e6bf54aa45_empty'
   )).*;
   ```
4. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRUCT<column_name STRING, data_type STRING>>>((
     SELECT IFNULL(ARRAY_AGG(column_info), [])
     FROM UNNEST(dataform_temp_table_columns) AS column_info
     WHERE column_info.column_name NOT IN UNNEST(dataform_columns)
   )).*;
   ```
5. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRING>>((
     SELECT IFNULL(ARRAY_AGG(column_name), [])
     FROM UNNEST(dataform_columns) AS column_name
     WHERE column_name NOT IN (SELECT col.column_name FROM UNNEST(dataform_temp_table_columns) AS col)
   )).*;
   ```
6. `DROP_TABLE`

   ```sql
   DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_fail_df_temp_4a0cd8e6bf54aa45_empty`
   ```
7. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TEMP TABLE `staging_table_temp_4fd1d869460d0054` AS (
     
   SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
   
   )
   ```
8. `SELECT`

   ```sql
   SELECT STRUCT<STRING>((
     SELECT STRING_AGG(FORMAT("`%s`", column_info.column_name), ", ")
     FROM UNNEST(dataform_temp_table_columns) AS column_info
   )).*;
   ```
9. `INSERT`; dml `{"inserted_row_count":3,"deleted_row_count":null,"updated_row_count":null}`

   ```sql
   insert into `flowtract-fixture.probe_dataform.x15df_sc_fail`
   (`k`, `v`, `w`)
   select `k`, `v`, `w`
   from `staging_table_temp_4fd1d869460d0054`
   ```
10. `DROP_TABLE`

   ```sql
   DROP TABLE IF EXISTS `staging_table_temp_4fd1d869460d0054`
   ```

## x15df_sc_ignore, task 0: job of type INSERT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `{"inserted_row_count":3,"deleted_row_count":null,"updated_row_count":null}`

```sql
insert into `flowtract-fixture.probe_dataform.x15df_sc_ignore`
(`k`,`v`,`w`)
select `k`,`v`,`w`
from (
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`

) as insertions
```


## x15df_sc_sync, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

```sql
BEGIN

-- Declare variables for schema comparison and strategy execution.
DECLARE dataform_columns ARRAY<STRING>;
DECLARE dataform_columns_list STRING;
DECLARE dataform_temp_table_columns ARRAY<STRUCT<column_name STRING, data_type STRING>>;
DECLARE dataform_columns_added ARRAY<STRUCT<column_name STRING, data_type STRING>>;
DECLARE dataform_columns_removed ARRAY<STRING>;
DECLARE dataform_invalid_removed_columns ARRAY<STRING>;


-- Create empty table to extract schema of new query.
CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_sc_sync_df_temp_1bc26b015e5626b5_empty` AS (
  SELECT * FROM (
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`

) AS insertions LIMIT 0
);


-- Compare schemas
SET dataform_columns = (
  SELECT IFNULL(ARRAY_AGG(DISTINCT column_name), [])
  FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.COLUMNS`
  WHERE table_name = 'x15df_sc_sync'
);

SET dataform_temp_table_columns = (
  SELECT IFNULL(ARRAY_AGG(STRUCT(column_name, data_type)), [])
  FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.COLUMNS`
  WHERE table_name = 'x15df_sc_sync_df_temp_1bc26b015e5626b5_empty'
);

SET dataform_columns_added = (
  SELECT IFNULL(ARRAY_AGG(column_info), [])
  FROM UNNEST(dataform_temp_table_columns) AS column_info
  WHERE column_info.column_name NOT IN UNNEST(dataform_columns)
);
SET dataform_columns_removed = (
  SELECT IFNULL(ARRAY_AGG(column_name), [])
  FROM UNNEST(dataform_columns) AS column_name
  WHERE column_name NOT IN (SELECT col.column_name FROM UNNEST(dataform_temp_table_columns) AS col)
);


-- Cleanup empty temp table
DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_sync_df_temp_1bc26b015e5626b5_empty`;
    


-- Validate schema change strategy (SYNCHRONIZE).
SET dataform_invalid_removed_columns = (
  SELECT IFNULL(ARRAY_AGG(col), []) FROM UNNEST(dataform_columns_removed) AS col WHERE LOWER(col) IN UNNEST([])
);

IF ARRAY_LENGTH(dataform_invalid_removed_columns) > 0 THEN
  RAISE USING MESSAGE = FORMAT(
    "Cannot drop columns %T as they are part of the unique key for table `flowtract-fixture.probe_dataform.x15df_sc_sync`",
    dataform_invalid_removed_columns
  );
END IF;

CREATE OR REPLACE TEMP TABLE `staging_table_temp_05a4391395484b3f` AS (
  
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`

);

-- Apply schema changes (SYNCHRONIZE).
IF ARRAY_LENGTH(dataform_columns_removed) > 0 THEN
  EXECUTE IMMEDIATE (
    "ALTER TABLE `flowtract-fixture.probe_dataform.x15df_sc_sync` " ||
    (
      SELECT STRING_AGG(FORMAT("DROP COLUMN IF EXISTS `%s`", col), ", ")
      FROM UNNEST(dataform_columns_removed) AS col
    )
  );
END IF;

IF ARRAY_LENGTH(dataform_columns_added) > 0 THEN
  EXECUTE IMMEDIATE (
    "ALTER TABLE `flowtract-fixture.probe_dataform.x15df_sc_sync` " ||
    (
      SELECT STRING_AGG(FORMAT("ADD COLUMN IF NOT EXISTS `%s` %s", column_info.column_name, column_info.data_type), ", ")
      FROM UNNEST(dataform_columns_added) AS column_info
    )
  );
END IF;

-- Prepare dynamic column lists for DML.
SET dataform_columns_list = (
  SELECT STRING_AGG(FORMAT("`%s`", column_info.column_name), ", ")
  FROM UNNEST(dataform_temp_table_columns) AS column_info
);

EXECUTE IMMEDIATE ("""	
insert into `flowtract-fixture.probe_dataform.x15df_sc_sync`
(""" || dataform_columns_list || """)
select """ || dataform_columns_list || """
from `staging_table_temp_05a4391395484b3f`""");

-- Cleanup staging table
DROP TABLE IF EXISTS `staging_table_temp_05a4391395484b3f`;
EXCEPTION WHEN ERROR THEN
  DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_sync_df_temp_1bc26b015e5626b5_empty`;
  RAISE;
END;
```

Child jobs (what the script executed, in order of creation):

1. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_sc_sync_df_temp_1bc26b015e5626b5_empty` AS (
     SELECT * FROM (
   SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
   
   ) AS insertions LIMIT 0
   )
   ```
2. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRING>>((
     SELECT IFNULL(ARRAY_AGG(DISTINCT column_name), [])
     FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.COLUMNS`
     WHERE table_name = 'x15df_sc_sync'
   )).*;
   ```
3. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRUCT<column_name STRING, data_type STRING>>>((
     SELECT IFNULL(ARRAY_AGG(STRUCT(column_name, data_type)), [])
     FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.COLUMNS`
     WHERE table_name = 'x15df_sc_sync_df_temp_1bc26b015e5626b5_empty'
   )).*;
   ```
4. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRUCT<column_name STRING, data_type STRING>>>((
     SELECT IFNULL(ARRAY_AGG(column_info), [])
     FROM UNNEST(dataform_temp_table_columns) AS column_info
     WHERE column_info.column_name NOT IN UNNEST(dataform_columns)
   )).*;
   ```
5. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRING>>((
     SELECT IFNULL(ARRAY_AGG(column_name), [])
     FROM UNNEST(dataform_columns) AS column_name
     WHERE column_name NOT IN (SELECT col.column_name FROM UNNEST(dataform_temp_table_columns) AS col)
   )).*;
   ```
6. `DROP_TABLE`

   ```sql
   DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_sync_df_temp_1bc26b015e5626b5_empty`
   ```
7. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRING>>((
     SELECT IFNULL(ARRAY_AGG(col), []) FROM UNNEST(dataform_columns_removed) AS col WHERE LOWER(col) IN UNNEST([])
   )).*;
   ```
8. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TEMP TABLE `staging_table_temp_05a4391395484b3f` AS (
     
   SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
   
   )
   ```
9. `SELECT`

   ```sql
   SELECT STRUCT<STRING>((
     SELECT STRING_AGG(FORMAT("`%s`", column_info.column_name), ", ")
     FROM UNNEST(dataform_temp_table_columns) AS column_info
   )).*;
   ```
10. `INSERT`; dml `{"inserted_row_count":3,"deleted_row_count":null,"updated_row_count":null}`

   ```sql
   insert into `flowtract-fixture.probe_dataform.x15df_sc_sync`
   (`k`, `v`, `w`)
   select `k`, `v`, `w`
   from `staging_table_temp_05a4391395484b3f`
   ```
11. `DROP_TABLE`

   ```sql
   DROP TABLE IF EXISTS `staging_table_temp_05a4391395484b3f`
   ```

## x15df_scm_sync, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

```sql
BEGIN

-- Declare variables for schema comparison and strategy execution.
DECLARE dataform_columns ARRAY<STRING>;
DECLARE dataform_columns_list STRING;
DECLARE dataform_columns_merge STRING;
DECLARE dataform_temp_table_columns ARRAY<STRUCT<column_name STRING, data_type STRING>>;
DECLARE dataform_columns_added ARRAY<STRUCT<column_name STRING, data_type STRING>>;
DECLARE dataform_columns_removed ARRAY<STRING>;
DECLARE dataform_invalid_removed_columns ARRAY<STRING>;


-- Create empty table to extract schema of new query.
CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_scm_sync_df_temp_835f512e7f418f94_empty` AS (
  SELECT * FROM (
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`

) AS insertions LIMIT 0
);


-- Compare schemas
SET dataform_columns = (
  SELECT IFNULL(ARRAY_AGG(DISTINCT column_name), [])
  FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.COLUMNS`
  WHERE table_name = 'x15df_scm_sync'
);

SET dataform_temp_table_columns = (
  SELECT IFNULL(ARRAY_AGG(STRUCT(column_name, data_type)), [])
  FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.COLUMNS`
  WHERE table_name = 'x15df_scm_sync_df_temp_835f512e7f418f94_empty'
);

SET dataform_columns_added = (
  SELECT IFNULL(ARRAY_AGG(column_info), [])
  FROM UNNEST(dataform_temp_table_columns) AS column_info
  WHERE column_info.column_name NOT IN UNNEST(dataform_columns)
);
SET dataform_columns_removed = (
  SELECT IFNULL(ARRAY_AGG(column_name), [])
  FROM UNNEST(dataform_columns) AS column_name
  WHERE column_name NOT IN (SELECT col.column_name FROM UNNEST(dataform_temp_table_columns) AS col)
);


-- Cleanup empty temp table
DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_scm_sync_df_temp_835f512e7f418f94_empty`;
    


-- Validate schema change strategy (SYNCHRONIZE).
SET dataform_invalid_removed_columns = (
  SELECT IFNULL(ARRAY_AGG(col), []) FROM UNNEST(dataform_columns_removed) AS col WHERE LOWER(col) IN UNNEST(["k"])
);

IF ARRAY_LENGTH(dataform_invalid_removed_columns) > 0 THEN
  RAISE USING MESSAGE = FORMAT(
    "Cannot drop columns %T as they are part of the unique key for table `flowtract-fixture.probe_dataform.x15df_scm_sync`",
    dataform_invalid_removed_columns
  );
END IF;

CREATE OR REPLACE TEMP TABLE `staging_table_temp_92a37f5d7dd77f27` AS (
  
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`

);

-- Apply schema changes (SYNCHRONIZE).
IF ARRAY_LENGTH(dataform_columns_removed) > 0 THEN
  EXECUTE IMMEDIATE (
    "ALTER TABLE `flowtract-fixture.probe_dataform.x15df_scm_sync` " ||
    (
      SELECT STRING_AGG(FORMAT("DROP COLUMN IF EXISTS `%s`", col), ", ")
      FROM UNNEST(dataform_columns_removed) AS col
    )
  );
END IF;

IF ARRAY_LENGTH(dataform_columns_added) > 0 THEN
  EXECUTE IMMEDIATE (
    "ALTER TABLE `flowtract-fixture.probe_dataform.x15df_scm_sync` " ||
    (
      SELECT STRING_AGG(FORMAT("ADD COLUMN IF NOT EXISTS `%s` %s", column_info.column_name, column_info.data_type), ", ")
      FROM UNNEST(dataform_columns_added) AS column_info
    )
  );
END IF;

-- Prepare dynamic column lists for DML.
SET dataform_columns_list = (
  SELECT STRING_AGG(FORMAT("`%s`", column_info.column_name), ", ")
  FROM UNNEST(dataform_temp_table_columns) AS column_info
);
SET dataform_columns_merge = (
  SELECT STRING_AGG(FORMAT("`%s` = DATAFORM_SOURCE.`%s`", column_info.column_name, column_info.column_name), ", ")
  FROM UNNEST(dataform_temp_table_columns) AS column_info
);

EXECUTE IMMEDIATE ("""
merge `flowtract-fixture.probe_dataform.x15df_scm_sync` DATAFORM_DEST
using `staging_table_temp_92a37f5d7dd77f27` DATAFORM_SOURCE
on DATAFORM_DEST.k = DATAFORM_SOURCE.k 

when matched then
  update set """ || dataform_columns_merge || """
when not matched then
  insert (""" || dataform_columns_list || """) values (""" || dataform_columns_list || """)""");

-- Cleanup staging table
DROP TABLE IF EXISTS `staging_table_temp_92a37f5d7dd77f27`;
EXCEPTION WHEN ERROR THEN
  DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_scm_sync_df_temp_835f512e7f418f94_empty`;
  RAISE;
END;
```

Child jobs (what the script executed, in order of creation):

1. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_scm_sync_df_temp_835f512e7f418f94_empty` AS (
     SELECT * FROM (
   SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
   
   ) AS insertions LIMIT 0
   )
   ```
2. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRING>>((
     SELECT IFNULL(ARRAY_AGG(DISTINCT column_name), [])
     FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.COLUMNS`
     WHERE table_name = 'x15df_scm_sync'
   )).*;
   ```
3. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRUCT<column_name STRING, data_type STRING>>>((
     SELECT IFNULL(ARRAY_AGG(STRUCT(column_name, data_type)), [])
     FROM `flowtract-fixture.probe_dataform.INFORMATION_SCHEMA.COLUMNS`
     WHERE table_name = 'x15df_scm_sync_df_temp_835f512e7f418f94_empty'
   )).*;
   ```
4. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRUCT<column_name STRING, data_type STRING>>>((
     SELECT IFNULL(ARRAY_AGG(column_info), [])
     FROM UNNEST(dataform_temp_table_columns) AS column_info
     WHERE column_info.column_name NOT IN UNNEST(dataform_columns)
   )).*;
   ```
5. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRING>>((
     SELECT IFNULL(ARRAY_AGG(column_name), [])
     FROM UNNEST(dataform_columns) AS column_name
     WHERE column_name NOT IN (SELECT col.column_name FROM UNNEST(dataform_temp_table_columns) AS col)
   )).*;
   ```
6. `DROP_TABLE`

   ```sql
   DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_scm_sync_df_temp_835f512e7f418f94_empty`
   ```
7. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRING>>((
     SELECT IFNULL(ARRAY_AGG(col), []) FROM UNNEST(dataform_columns_removed) AS col WHERE LOWER(col) IN UNNEST(["k"])
   )).*;
   ```
8. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TEMP TABLE `staging_table_temp_92a37f5d7dd77f27` AS (
     
   SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
   
   )
   ```
9. `SELECT`

   ```sql
   SELECT STRUCT<STRING>((
     SELECT STRING_AGG(FORMAT("`%s`", column_info.column_name), ", ")
     FROM UNNEST(dataform_temp_table_columns) AS column_info
   )).*;
   ```
10. `SELECT`

   ```sql
   SELECT STRUCT<STRING>((
     SELECT STRING_AGG(FORMAT("`%s` = DATAFORM_SOURCE.`%s`", column_info.column_name, column_info.column_name), ", ")
     FROM UNNEST(dataform_temp_table_columns) AS column_info
   )).*;
   ```
11. `MERGE`; dml `{"inserted_row_count":2,"deleted_row_count":0,"updated_row_count":1}`

   ```sql
   merge `flowtract-fixture.probe_dataform.x15df_scm_sync` DATAFORM_DEST
   using `staging_table_temp_92a37f5d7dd77f27` DATAFORM_SOURCE
   on DATAFORM_DEST.k = DATAFORM_SOURCE.k 
   
   when matched then
     update set `k` = DATAFORM_SOURCE.`k`, `v` = DATAFORM_SOURCE.`v`, `w` = DATAFORM_SOURCE.`w`
   when not matched then
     insert (`k`, `v`, `w`) values (`k`, `v`, `w`)
   ```
12. `DROP_TABLE`

   ```sql
   DROP TABLE IF EXISTS `staging_table_temp_92a37f5d7dd77f27`
   ```

## x15df_swap_i, task 0: job of type INSERT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `{"inserted_row_count":3,"deleted_row_count":null,"updated_row_count":null}`

```sql
insert into `flowtract-fixture.probe_dataform.x15df_swap_i`
(`k`,`v`)
select `k`,`v`
from (
SELECT k, v FROM `flowtract-fixture.probe_source.x15df_src`

) as insertions
```


## x15df_swap_t, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_swap_t` as 
SELECT k, v FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_swap_v, task 0: job of type CREATE_VIEW, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace view `flowtract-fixture.probe_dataform.x15df_swap_v` as 
SELECT k, v FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_tbl, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"b_present"},{"key":"probe","value":"x15"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace table `flowtract-fixture.probe_dataform.x15df_tbl` as 
SELECT k, v, w FROM `flowtract-fixture.probe_source.x15df_src`
```


## x15df_dyn_out, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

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
2. `INSERT`; dml `{"inserted_row_count":1,"deleted_row_count":null,"updated_row_count":null}`

   ```sql
   INSERT INTO `flowtract-fixture.probe_dataform.x15df_dyn_out` (gen, how) SELECT MAX(gen) + 1, 'appended' FROM `flowtract-fixture.probe_dataform.x15df_dyn_out`
   ```

## x15df_op_merge, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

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
2. `MERGE`; dml `{"inserted_row_count":1,"deleted_row_count":0,"updated_row_count":1}`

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

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

```sql
CREATE TABLE IF NOT EXISTS `flowtract-fixture.probe_dataform.x15df_side` (tag STRING, n INT64)
```


## x15df_ops, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

```sql
DECLARE x15_mode STRING DEFAULT 'incremental';
INSERT INTO `flowtract-fixture.probe_dataform.x15df_side` (tag, n) VALUES (CONCAT('ops_pre_', x15_mode), 1);
insert into `flowtract-fixture.probe_dataform.x15df_ops`
(`k`,`v`,`w`,`mode`)
select `k`,`v`,`w`,`mode`
from (


SELECT k, v, w, x15_mode AS mode FROM `flowtract-fixture.probe_source.x15df_src`

) as insertions;
INSERT INTO `flowtract-fixture.probe_dataform.x15df_side` (tag, n) SELECT CONCAT('ops_post_', x15_mode), COUNT(*) FROM `flowtract-fixture.probe_dataform.x15df_ops`
```

Child jobs (what the script executed, in order of creation):

1. `INSERT`; dml `{"inserted_row_count":1,"deleted_row_count":null,"updated_row_count":null}`

   ```sql
   INSERT INTO `flowtract-fixture.probe_dataform.x15df_side` (tag, n) VALUES (CONCAT('ops_pre_', x15_mode), 1)
   ```
2. `INSERT`; dml `{"inserted_row_count":3,"deleted_row_count":null,"updated_row_count":null}`

   ```sql
   insert into `flowtract-fixture.probe_dataform.x15df_ops`
   (`k`,`v`,`w`,`mode`)
   select `k`,`v`,`w`,`mode`
   from (
   
   
   SELECT k, v, w, x15_mode AS mode FROM `flowtract-fixture.probe_source.x15df_src`
   
   ) as insertions
   ```
3. `INSERT`; dml `{"inserted_row_count":1,"deleted_row_count":null,"updated_row_count":null}`

   ```sql
   INSERT INTO `flowtract-fixture.probe_dataform.x15df_side` (tag, n) SELECT CONCAT('ops_post_', x15_mode), COUNT(*) FROM `flowtract-fixture.probe_dataform.x15df_ops`
   ```

## x15df_postfail, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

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

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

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

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

```sql
create or replace view `flowtract-fixture.probe_dataform.x15df_view` as 
SELECT k, v FROM `flowtract-fixture.probe_dataform.x15df_tbl` WHERE k IS NOT NULL
```


## x15df_op_out, task 0: job of type CREATE_TABLE_AS_SELECT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

```sql
CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_op_out` AS SELECT k, v FROM `flowtract-fixture.probe_dataform.x15df_tbl`
```


## x15df_op_write, task 0: job of type SCRIPT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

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

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

```sql
      create or replace view `flowtract-fixture.probe_dataform.x15df_assert` as 
SELECT * FROM `flowtract-fixture.probe_dataform.x15df_tbl` WHERE w < 0
```


## x15df_assert, task 1: job of type SELECT, state DONE

labels: `[{"key":"x15case","value":"b_present"}]`; priority INTERACTIVE; dml: `null`

```sql
select sum(1) as row_count from `flowtract-fixture.probe_dataform.x15df_assert`
```


