# g_type - schema change: column w is STRING in the query, INT64 in the table

Flags: `--actions x15df_sc*` `--vars=shape=type,postfail=0`

## x15df_sc_extend, task 0: job of type SCRIPT, state DONE, error: Query error: Query column 3 has type STRING which cannot be inserted into column w, which has type INT64 at [4:1]

labels: `[{"key":"x15case","value":"g_type"}]`; priority INTERACTIVE; dml: `null`

```sql
BEGIN

-- Declare variables for schema comparison and strategy execution.
DECLARE dataform_columns ARRAY<STRING>;
DECLARE dataform_columns_list STRING;
DECLARE dataform_temp_table_columns ARRAY<STRUCT<column_name STRING, data_type STRING>>;
DECLARE dataform_columns_added ARRAY<STRUCT<column_name STRING, data_type STRING>>;
DECLARE dataform_columns_removed ARRAY<STRING>;


-- Create empty table to extract schema of new query.
CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_sc_extend_df_temp_1ed76090b3a92b50_empty` AS (
  SELECT * FROM (
SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`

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
  WHERE table_name = 'x15df_sc_extend_df_temp_1ed76090b3a92b50_empty'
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
DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_extend_df_temp_1ed76090b3a92b50_empty`;
    


-- Validate schema change strategy (EXTEND).
IF ARRAY_LENGTH(dataform_columns_removed) > 0 THEN
  RAISE USING MESSAGE = FORMAT(
    "Column removals are not allowed when on_schema_change = 'EXTEND'. Removed columns: %T",
    dataform_columns_removed
  );
END IF;

CREATE OR REPLACE TEMP TABLE `staging_table_temp_96e4bb90ae93df82` AS (
  
SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`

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
from `staging_table_temp_96e4bb90ae93df82`""");

-- Cleanup staging table
DROP TABLE IF EXISTS `staging_table_temp_96e4bb90ae93df82`;
EXCEPTION WHEN ERROR THEN
  DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_extend_df_temp_1ed76090b3a92b50_empty`;
  RAISE;
END;
```

Child jobs (what the script executed, in order of creation):

1. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_sc_extend_df_temp_1ed76090b3a92b50_empty` AS (
     SELECT * FROM (
   SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`
   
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
     WHERE table_name = 'x15df_sc_extend_df_temp_1ed76090b3a92b50_empty'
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
   DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_extend_df_temp_1ed76090b3a92b50_empty`
   ```
7. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TEMP TABLE `staging_table_temp_96e4bb90ae93df82` AS (
     
   SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`
   
   )
   ```
8. `SELECT`

   ```sql
   SELECT STRUCT<STRING>((
     SELECT STRING_AGG(FORMAT("`%s`", column_info.column_name), ", ")
     FROM UNNEST(dataform_temp_table_columns) AS column_info
   )).*;
   ```
9. `INSERT`; ERROR: Query column 3 has type STRING which cannot be inserted into column w, which has type INT64 at [3:1]

   ```sql
   insert into `flowtract-fixture.probe_dataform.x15df_sc_extend`
   (`k`, `v`, `w`)
   select `k`, `v`, `w`
   from `staging_table_temp_96e4bb90ae93df82`
   ```
10. `DROP_TABLE`

   ```sql
   DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_extend_df_temp_1ed76090b3a92b50_empty`
   ```

## x15df_sc_fail, task 0: job of type SCRIPT, state DONE, error: Query error: Query column 3 has type STRING which cannot be inserted into column w, which has type INT64 at [4:1]

labels: `[{"key":"x15case","value":"g_type"}]`; priority INTERACTIVE; dml: `null`

```sql
BEGIN

-- Declare variables for schema comparison and strategy execution.
DECLARE dataform_columns ARRAY<STRING>;
DECLARE dataform_columns_list STRING;
DECLARE dataform_temp_table_columns ARRAY<STRUCT<column_name STRING, data_type STRING>>;
DECLARE dataform_columns_added ARRAY<STRUCT<column_name STRING, data_type STRING>>;
DECLARE dataform_columns_removed ARRAY<STRING>;


-- Create empty table to extract schema of new query.
CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_sc_fail_df_temp_2c04fd5444f38175_empty` AS (
  SELECT * FROM (
SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`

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
  WHERE table_name = 'x15df_sc_fail_df_temp_2c04fd5444f38175_empty'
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
DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_fail_df_temp_2c04fd5444f38175_empty`;
    


-- Validate schema change strategy (FAIL).
IF ARRAY_LENGTH(dataform_columns_added) > 0 OR ARRAY_LENGTH(dataform_columns_removed) > 0 THEN
  RAISE USING MESSAGE = FORMAT(
    "Schema mismatch defined by on_schema_change = 'FAIL'. Added columns: %T, removed columns: %T",
    dataform_columns_added,
    dataform_columns_removed
  );
END IF;

CREATE OR REPLACE TEMP TABLE `staging_table_temp_814c40e778dce94a` AS (
  
SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`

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
from `staging_table_temp_814c40e778dce94a`""");

-- Cleanup staging table
DROP TABLE IF EXISTS `staging_table_temp_814c40e778dce94a`;
EXCEPTION WHEN ERROR THEN
  DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_fail_df_temp_2c04fd5444f38175_empty`;
  RAISE;
END;
```

Child jobs (what the script executed, in order of creation):

1. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_sc_fail_df_temp_2c04fd5444f38175_empty` AS (
     SELECT * FROM (
   SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`
   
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
     WHERE table_name = 'x15df_sc_fail_df_temp_2c04fd5444f38175_empty'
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
   DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_fail_df_temp_2c04fd5444f38175_empty`
   ```
7. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TEMP TABLE `staging_table_temp_814c40e778dce94a` AS (
     
   SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`
   
   )
   ```
8. `SELECT`

   ```sql
   SELECT STRUCT<STRING>((
     SELECT STRING_AGG(FORMAT("`%s`", column_info.column_name), ", ")
     FROM UNNEST(dataform_temp_table_columns) AS column_info
   )).*;
   ```
9. `INSERT`; ERROR: Query column 3 has type STRING which cannot be inserted into column w, which has type INT64 at [3:1]

   ```sql
   insert into `flowtract-fixture.probe_dataform.x15df_sc_fail`
   (`k`, `v`, `w`)
   select `k`, `v`, `w`
   from `staging_table_temp_814c40e778dce94a`
   ```
10. `DROP_TABLE`

   ```sql
   DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_fail_df_temp_2c04fd5444f38175_empty`
   ```

## x15df_sc_ignore, task 0: job of type INSERT, state DONE, error: Query column 3 has type STRING which cannot be inserted into column w, which has type INT64 at [3:1]

labels: `[{"key":"x15case","value":"g_type"}]`; priority INTERACTIVE; dml: `null`

```sql
insert into `flowtract-fixture.probe_dataform.x15df_sc_ignore`
(`k`,`v`,`w`)
select `k`,`v`,`w`
from (
SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`

) as insertions
```


## x15df_sc_sync, task 0: job of type SCRIPT, state DONE, error: Query error: Query column 3 has type STRING which cannot be inserted into column w, which has type INT64 at [4:1]

labels: `[{"key":"x15case","value":"g_type"}]`; priority INTERACTIVE; dml: `null`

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
CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_sc_sync_df_temp_d025a4031e321ad7_empty` AS (
  SELECT * FROM (
SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`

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
  WHERE table_name = 'x15df_sc_sync_df_temp_d025a4031e321ad7_empty'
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
DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_sync_df_temp_d025a4031e321ad7_empty`;
    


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

CREATE OR REPLACE TEMP TABLE `staging_table_temp_a40e4efc74006712` AS (
  
SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`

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
from `staging_table_temp_a40e4efc74006712`""");

-- Cleanup staging table
DROP TABLE IF EXISTS `staging_table_temp_a40e4efc74006712`;
EXCEPTION WHEN ERROR THEN
  DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_sync_df_temp_d025a4031e321ad7_empty`;
  RAISE;
END;
```

Child jobs (what the script executed, in order of creation):

1. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_sc_sync_df_temp_d025a4031e321ad7_empty` AS (
     SELECT * FROM (
   SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`
   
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
     WHERE table_name = 'x15df_sc_sync_df_temp_d025a4031e321ad7_empty'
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
   DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_sync_df_temp_d025a4031e321ad7_empty`
   ```
7. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRING>>((
     SELECT IFNULL(ARRAY_AGG(col), []) FROM UNNEST(dataform_columns_removed) AS col WHERE LOWER(col) IN UNNEST([])
   )).*;
   ```
8. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TEMP TABLE `staging_table_temp_a40e4efc74006712` AS (
     
   SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`
   
   )
   ```
9. `SELECT`

   ```sql
   SELECT STRUCT<STRING>((
     SELECT STRING_AGG(FORMAT("`%s`", column_info.column_name), ", ")
     FROM UNNEST(dataform_temp_table_columns) AS column_info
   )).*;
   ```
10. `INSERT`; ERROR: Query column 3 has type STRING which cannot be inserted into column w, which has type INT64 at [3:1]

   ```sql
   insert into `flowtract-fixture.probe_dataform.x15df_sc_sync`
   (`k`, `v`, `w`)
   select `k`, `v`, `w`
   from `staging_table_temp_a40e4efc74006712`
   ```
11. `DROP_TABLE`

   ```sql
   DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_sc_sync_df_temp_d025a4031e321ad7_empty`
   ```

## x15df_scm_sync, task 0: job of type SCRIPT, state DONE, error: Query error: Value of type STRING cannot be assigned to w, which has type INT64 at [7:74]

labels: `[{"key":"x15case","value":"g_type"}]`; priority INTERACTIVE; dml: `null`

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
CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_scm_sync_df_temp_47772c61189401bb_empty` AS (
  SELECT * FROM (
SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`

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
  WHERE table_name = 'x15df_scm_sync_df_temp_47772c61189401bb_empty'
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
DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_scm_sync_df_temp_47772c61189401bb_empty`;
    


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

CREATE OR REPLACE TEMP TABLE `staging_table_temp_06883a69e6639ef8` AS (
  
SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`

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
using `staging_table_temp_06883a69e6639ef8` DATAFORM_SOURCE
on DATAFORM_DEST.k = DATAFORM_SOURCE.k 

when matched then
  update set """ || dataform_columns_merge || """
when not matched then
  insert (""" || dataform_columns_list || """) values (""" || dataform_columns_list || """)""");

-- Cleanup staging table
DROP TABLE IF EXISTS `staging_table_temp_06883a69e6639ef8`;
EXCEPTION WHEN ERROR THEN
  DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_scm_sync_df_temp_47772c61189401bb_empty`;
  RAISE;
END;
```

Child jobs (what the script executed, in order of creation):

1. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TABLE `flowtract-fixture.probe_dataform.x15df_scm_sync_df_temp_47772c61189401bb_empty` AS (
     SELECT * FROM (
   SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`
   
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
     WHERE table_name = 'x15df_scm_sync_df_temp_47772c61189401bb_empty'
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
   DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_scm_sync_df_temp_47772c61189401bb_empty`
   ```
7. `SELECT`

   ```sql
   SELECT STRUCT<ARRAY<STRING>>((
     SELECT IFNULL(ARRAY_AGG(col), []) FROM UNNEST(dataform_columns_removed) AS col WHERE LOWER(col) IN UNNEST(["k"])
   )).*;
   ```
8. `CREATE_TABLE_AS_SELECT`

   ```sql
   CREATE OR REPLACE TEMP TABLE `staging_table_temp_06883a69e6639ef8` AS (
     
   SELECT k, v, CAST(w AS STRING) AS w FROM `flowtract-fixture.probe_source.x15df_src`
   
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
11. `MERGE`; dml `{"inserted_row_count":null,"deleted_row_count":null,"updated_row_count":null}`; ERROR: Value of type STRING cannot be assigned to w, which has type INT64 at [6:74]

   ```sql
   merge `flowtract-fixture.probe_dataform.x15df_scm_sync` DATAFORM_DEST
   using `staging_table_temp_06883a69e6639ef8` DATAFORM_SOURCE
   on DATAFORM_DEST.k = DATAFORM_SOURCE.k 
   
   when matched then
     update set `k` = DATAFORM_SOURCE.`k`, `v` = DATAFORM_SOURCE.`v`, `w` = DATAFORM_SOURCE.`w`
   when not matched then
     insert (`k`, `v`, `w`) values (`k`, `v`, `w`)
   ```
12. `DROP_TABLE`

   ```sql
   DROP TABLE IF EXISTS `flowtract-fixture.probe_dataform.x15df_scm_sync_df_temp_47772c61189401bb_empty`
   ```

