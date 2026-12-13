| model | case | state before | statement sent | compiled SELECT contained verbatim in the statement | flags.FULL_REFRESH / should_full_refresh() / is_incremental() as rendered | `branch` text |
|---|---|---|---|---|---|---|
| x17fr_flag | dbt compile | absent | (none) | - | (not rendered by this model) | creation |
| x17fr_flag | dbt run | absent | CREATE OR REPLACE TABLE ... AS | yes | (not rendered by this model) | creation |
| x17fr_flag | dbt compile | present | (none) | - | (not rendered by this model) | incremental |
| x17fr_flag | dbt run | present | MERGE | yes | (not rendered by this model) | incremental |
| x17fr_flag | dbt compile --full-refresh | present | (none) | - | (not rendered by this model) | full_refresh_flag |
| x17fr_flag | dbt run --full-refresh | present | CREATE OR REPLACE TABLE ... AS | yes | (not rendered by this model) | full_refresh_flag |
| x17fr_flag | dbt compile --full-refresh | absent | (none) | - | (not rendered by this model) | full_refresh_flag |
| x17fr_flag | dbt run --full-refresh | absent | CREATE OR REPLACE TABLE ... AS | yes | (not rendered by this model) | full_refresh_flag |
| x17fr_sfr | dbt compile | absent | (none) | - | (not rendered by this model) | creation |
| x17fr_sfr | dbt run | absent | CREATE OR REPLACE TABLE ... AS | yes | (not rendered by this model) | creation |
| x17fr_sfr | dbt compile | present | (none) | - | (not rendered by this model) | incremental |
| x17fr_sfr | dbt run | present | MERGE | yes | (not rendered by this model) | incremental |
| x17fr_sfr | dbt compile --full-refresh | present | (none) | - | (not rendered by this model) | should_full_refresh |
| x17fr_sfr | dbt run --full-refresh | present | CREATE OR REPLACE TABLE ... AS | yes | (not rendered by this model) | should_full_refresh |
| x17fr_sfr | dbt compile --full-refresh | absent | (none) | - | (not rendered by this model) | should_full_refresh |
| x17fr_sfr | dbt run --full-refresh | absent | CREATE OR REPLACE TABLE ... AS | yes | (not rendered by this model) | should_full_refresh |
| x17fr_cfg_none | dbt compile | absent | (none) | - | False / False / False | creation |
| x17fr_cfg_none | dbt run | absent | CREATE OR REPLACE TABLE ... AS | yes | False / False / False | creation |
| x17fr_cfg_none | dbt compile | present | (none) | - | False / False / True | incremental |
| x17fr_cfg_none | dbt run | present | MERGE | yes | False / False / True | incremental |
| x17fr_cfg_none | dbt compile --full-refresh | present | (none) | - | True / True / False | full_refresh_flag |
| x17fr_cfg_none | dbt run --full-refresh | present | CREATE OR REPLACE TABLE ... AS | yes | True / True / False | full_refresh_flag |
| x17fr_cfg_none | dbt compile --full-refresh | absent | (none) | - | True / True / False | full_refresh_flag |
| x17fr_cfg_none | dbt run --full-refresh | absent | CREATE OR REPLACE TABLE ... AS | yes | True / True / False | full_refresh_flag |
| x17fr_cfg_false | dbt compile | absent | (none) | - | False / False / False | creation |
| x17fr_cfg_false | dbt run | absent | CREATE OR REPLACE TABLE ... AS | yes | False / False / False | creation |
| x17fr_cfg_false | dbt compile | present | (none) | - | False / False / True | incremental |
| x17fr_cfg_false | dbt run | present | MERGE | yes | False / False / True | incremental |
| x17fr_cfg_false | dbt compile --full-refresh | present | (none) | - | True / False / True | full_refresh_flag |
| x17fr_cfg_false | dbt run --full-refresh | present | MERGE | yes | True / False / True | full_refresh_flag |
| x17fr_cfg_false | dbt compile --full-refresh | absent | (none) | - | True / False / False | full_refresh_flag |
| x17fr_cfg_false | dbt run --full-refresh | absent | CREATE OR REPLACE TABLE ... AS | yes | True / False / False | full_refresh_flag |
| x17fr_cfg_true | dbt compile | absent | (none) | - | False / True / False | creation |
| x17fr_cfg_true | dbt run | absent | CREATE OR REPLACE TABLE ... AS | yes | False / True / False | creation |
| x17fr_cfg_true | dbt compile | present | (none) | - | False / True / False | creation |
| x17fr_cfg_true | dbt run | present | CREATE OR REPLACE TABLE ... AS | yes | False / True / False | creation |
| x17fr_cfg_true | dbt compile --full-refresh | present | (none) | - | True / True / False | full_refresh_flag |
| x17fr_cfg_true | dbt run --full-refresh | present | CREATE OR REPLACE TABLE ... AS | yes | True / True / False | full_refresh_flag |
| x17fr_cfg_true | dbt compile --full-refresh | absent | (none) | - | True / True / False | full_refresh_flag |
| x17fr_cfg_true | dbt run --full-refresh | absent | CREATE OR REPLACE TABLE ... AS | yes | True / True / False | full_refresh_flag |
| x17fr_plain | dbt compile | absent | (none) | - | (not rendered by this model) | plain |
| x17fr_plain | dbt run | absent | CREATE OR REPLACE TABLE ... AS | yes | (not rendered by this model) | plain |
| x17fr_plain | dbt compile | present | (none) | - | (not rendered by this model) | plain |
| x17fr_plain | dbt run | present | MERGE | yes | (not rendered by this model) | plain |
| x17fr_plain | dbt compile --full-refresh | present | (none) | - | (not rendered by this model) | plain |
| x17fr_plain | dbt run --full-refresh | present | CREATE OR REPLACE TABLE ... AS | yes | (not rendered by this model) | plain |
| x17fr_plain | dbt compile --full-refresh | absent | (none) | - | (not rendered by this model) | plain |
| x17fr_plain | dbt run --full-refresh | absent | CREATE OR REPLACE TABLE ... AS | yes | (not rendered by this model) | plain |
