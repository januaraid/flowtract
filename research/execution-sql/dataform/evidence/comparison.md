# Statements per case: build-only (B), dry run (D), run (R), sent (S), job history (H)

| case | action | task | B vs R | D vs R | R vs S | S vs H | status of the run | jobs: parent type -> child types |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| a_absent | x15df_app | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| a_absent | x15df_builtin | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| a_absent | x15df_disabled | - | | | | | DISABLED | |
| a_absent | x15df_io | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| a_absent | x15df_jit | 0 | n/a | n/a | n/a | n/a | FAILED |  |
| a_absent | x15df_js | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| a_absent | x15df_mrg | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| a_absent | x15df_mv | 0 | = | = | = | = | SUCCESSFUL | CREATE_MATERIALIZED_VIEW -> (no child job) |
| a_absent | x15df_ord | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| a_absent | x15df_prot | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| a_absent | x15df_sc_extend | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| a_absent | x15df_sc_fail | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| a_absent | x15df_sc_ignore | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| a_absent | x15df_sc_sync | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| a_absent | x15df_scm_sync | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| a_absent | x15df_swap_i | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> DROP_VIEW, CREATE_TABLE_AS_SELECT |
| a_absent | x15df_swap_t | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> DROP_VIEW, CREATE_TABLE_AS_SELECT |
| a_absent | x15df_swap_v | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> DROP_TABLE, CREATE_VIEW |
| a_absent | x15df_tbl | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| a_absent | x15df_dyn_out | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> SELECT, CREATE_TABLE_AS_SELECT |
| a_absent | x15df_op_merge | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> CREATE_TABLE, MERGE |
| a_absent | x15df_side | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE -> (no child job) |
| a_absent | x15df_ops | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> INSERT, CREATE_TABLE_AS_SELECT, INSERT |
| a_absent | x15df_postfail | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> INSERT, CREATE_TABLE_AS_SELECT, SELECT |
| a_absent | x15df_op_txn | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> BEGIN_TRANSACTION, INSERT, COMMIT_TRANSACTION |
| a_absent | x15df_view | 0 | = | = | = | = | SUCCESSFUL | CREATE_VIEW -> (no child job) |
| a_absent | x15df_op_out | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| a_absent | x15df_op_write | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> INSERT, UPDATE |
| a_absent | x15df_assert | 0 | = | = | = | = | SUCCESSFUL | CREATE_VIEW -> (no child job) |
| a_absent | x15df_assert | 1 | = | n/a | = | = | SUCCESSFUL | SELECT -> (no child job) |
| b_present | x15df_app | 0 | = | = | = | = | SUCCESSFUL | INSERT -> (no child job) |
| b_present | x15df_builtin | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| b_present | x15df_disabled | - | | | | | DISABLED | |
| b_present | x15df_io | 0 | ~id | ~id | = | = | SUCCESSFUL | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, MERGE, DROP_TABLE |
| b_present | x15df_jit | 0 | DIFF | DIFF | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| b_present | x15df_js | 0 | = | = | = | = | SUCCESSFUL | MERGE -> (no child job) |
| b_present | x15df_mrg | 0 | = | = | = | = | SUCCESSFUL | MERGE -> (no child job) |
| b_present | x15df_mv | 0 | = | = | = | = | SUCCESSFUL | CREATE_MATERIALIZED_VIEW -> (no child job) |
| b_present | x15df_ord | 0 | = | = | = | = | SUCCESSFUL | MERGE -> (no child job) |
| b_present | x15df_prot | 0 | = | = | = | = | SUCCESSFUL | INSERT -> (no child job) |
| b_present | x15df_sc_extend | 0 | ~id | ~id | = | = | SUCCESSFUL | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, SELECT, SELECT, SELECT, DROP_TABLE, CREATE_TABLE_AS_SELECT, SELECT, INSERT, DROP_TABLE |
| b_present | x15df_sc_fail | 0 | ~id | ~id | = | = | SUCCESSFUL | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, SELECT, SELECT, SELECT, DROP_TABLE, CREATE_TABLE_AS_SELECT, SELECT, INSERT, DROP_TABLE |
| b_present | x15df_sc_ignore | 0 | = | = | = | = | SUCCESSFUL | INSERT -> (no child job) |
| b_present | x15df_sc_sync | 0 | ~id | ~id | = | = | SUCCESSFUL | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, SELECT, SELECT, SELECT, DROP_TABLE, SELECT, CREATE_TABLE_AS_SELECT, SELECT, INSERT, DROP_TABLE |
| b_present | x15df_scm_sync | 0 | ~id | ~id | = | = | SUCCESSFUL | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, SELECT, SELECT, SELECT, DROP_TABLE, SELECT, CREATE_TABLE_AS_SELECT, SELECT, SELECT, MERGE, DROP_TABLE |
| b_present | x15df_swap_i | 0 | = | = | = | = | SUCCESSFUL | INSERT -> (no child job) |
| b_present | x15df_swap_t | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| b_present | x15df_swap_v | 0 | = | = | = | = | SUCCESSFUL | CREATE_VIEW -> (no child job) |
| b_present | x15df_tbl | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| b_present | x15df_dyn_out | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> SELECT, INSERT |
| b_present | x15df_op_merge | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> CREATE_TABLE, MERGE |
| b_present | x15df_side | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE -> (no child job) |
| b_present | x15df_ops | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> INSERT, INSERT, INSERT |
| b_present | x15df_postfail | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> INSERT, CREATE_TABLE_AS_SELECT, SELECT |
| b_present | x15df_op_txn | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> BEGIN_TRANSACTION, INSERT, COMMIT_TRANSACTION |
| b_present | x15df_view | 0 | = | = | = | = | SUCCESSFUL | CREATE_VIEW -> (no child job) |
| b_present | x15df_op_out | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| b_present | x15df_op_write | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> INSERT, UPDATE |
| b_present | x15df_assert | 0 | = | = | = | = | SUCCESSFUL | CREATE_VIEW -> (no child job) |
| b_present | x15df_assert | 1 | = | = | = | = | SUCCESSFUL | SELECT -> (no child job) |
| c_nullagain | x15df_app | 0 | = | = | = | = | SUCCESSFUL | INSERT -> (no child job) |
| c_nullagain | x15df_js | 0 | = | = | = | = | SUCCESSFUL | MERGE -> (no child job) |
| c_nullagain | x15df_mrg | 0 | = | = | = | = | SUCCESSFUL | MERGE -> (no child job) |
| c_nullagain | x15df_ord | 0 | = | = | = | = | SUCCESSFUL | MERGE -> (no child job) |
| d_duptarget | x15df_mrg | 0 | = | = | = | = | SUCCESSFUL | MERGE -> (no child job) |
| e_dupsource | x15df_app | 0 | = | = | = | = | SUCCESSFUL | INSERT -> (no child job) |
| e_dupsource | x15df_js | 0 | = | = | = | = | FAILED | MERGE -> (no child job) |
| e_dupsource | x15df_mrg | 0 | = | = | = | = | FAILED | MERGE -> (no child job) |
| e_dupsource | x15df_ord | 0 | = | = | = | = | FAILED | MERGE -> (no child job) |
| f_empty | x15df_app | 0 | = | = | = | = | SUCCESSFUL | INSERT -> (no child job) |
| f_empty | x15df_mrg | 0 | = | = | = | = | SUCCESSFUL | MERGE -> (no child job) |
| g_add | x15df_sc_extend | 0 | ~id | ~id | = | = | SUCCESSFUL | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, SELECT, SELECT, SELECT, DROP_TABLE, CREATE_TABLE_AS_SELECT, SELECT, ALTER_TABLE, SELECT, INSERT, DROP_TABLE |
| g_add | x15df_sc_fail | 0 | ~id | ~id | = | = | FAILED | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, SELECT, SELECT, SELECT, DROP_TABLE, DROP_TABLE |
| g_add | x15df_sc_ignore | 0 | = | = | = | = | SUCCESSFUL | INSERT -> (no child job) |
| g_add | x15df_sc_sync | 0 | ~id | ~id | = | = | SUCCESSFUL | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, SELECT, SELECT, SELECT, DROP_TABLE, SELECT, CREATE_TABLE_AS_SELECT, SELECT, ALTER_TABLE, SELECT, INSERT, DROP_TABLE |
| g_add | x15df_scm_sync | 0 | ~id | ~id | = | = | SUCCESSFUL | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, SELECT, SELECT, SELECT, DROP_TABLE, SELECT, CREATE_TABLE_AS_SELECT, SELECT, ALTER_TABLE, SELECT, SELECT, MERGE, DROP_TABLE |
| g_remove | x15df_sc_extend | 0 | ~id | ~id | = | = | FAILED | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, SELECT, SELECT, SELECT, DROP_TABLE, DROP_TABLE |
| g_remove | x15df_sc_fail | 0 | ~id | ~id | = | = | FAILED | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, SELECT, SELECT, SELECT, DROP_TABLE, DROP_TABLE |
| g_remove | x15df_sc_ignore | 0 | = | = | = | = | FAILED | INSERT -> (no child job) |
| g_remove | x15df_sc_sync | 0 | ~id | ~id | = | = | SUCCESSFUL | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, SELECT, SELECT, SELECT, DROP_TABLE, SELECT, CREATE_TABLE_AS_SELECT, SELECT, ALTER_TABLE, SELECT, INSERT, DROP_TABLE |
| g_remove | x15df_scm_sync | 0 | ~id | ~id | = | = | SUCCESSFUL | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, SELECT, SELECT, SELECT, DROP_TABLE, SELECT, CREATE_TABLE_AS_SELECT, SELECT, ALTER_TABLE, SELECT, SELECT, MERGE, DROP_TABLE |
| g_type | x15df_sc_extend | 0 | ~id | ~id | = | = | FAILED | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, SELECT, SELECT, SELECT, DROP_TABLE, CREATE_TABLE_AS_SELECT, SELECT, INSERT, DROP_TABLE |
| g_type | x15df_sc_fail | 0 | ~id | ~id | = | = | FAILED | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, SELECT, SELECT, SELECT, DROP_TABLE, CREATE_TABLE_AS_SELECT, SELECT, INSERT, DROP_TABLE |
| g_type | x15df_sc_ignore | 0 | = | = | = | = | FAILED | INSERT -> (no child job) |
| g_type | x15df_sc_sync | 0 | ~id | ~id | = | = | FAILED | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, SELECT, SELECT, SELECT, DROP_TABLE, SELECT, CREATE_TABLE_AS_SELECT, SELECT, INSERT, DROP_TABLE |
| g_type | x15df_scm_sync | 0 | ~id | ~id | = | = | FAILED | SCRIPT -> CREATE_TABLE_AS_SELECT, SELECT, SELECT, SELECT, SELECT, DROP_TABLE, SELECT, CREATE_TABLE_AS_SELECT, SELECT, SELECT, MERGE, DROP_TABLE |
| h_fullrefresh | x15df_app | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| h_fullrefresh | x15df_io | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| h_fullrefresh | x15df_mrg | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| h_fullrefresh | x15df_ops | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> INSERT, CREATE_TABLE_AS_SELECT, INSERT |
| h_fullrefresh | x15df_prot | 0 | = | = | = | = | SUCCESSFUL | INSERT -> (no child job) |
| h_override | x15df_prot | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| i_postfail | x15df_postfail | 0 | = | = | = | = | FAILED | SCRIPT -> INSERT, CREATE_TABLE_AS_SELECT, SELECT |
| i_postfail | x15df_op_txn | 0 | = | = | = | = | FAILED | SCRIPT -> BEGIN_TRANSACTION, INSERT, SELECT, ROLLBACK_TRANSACTION |
| j_assert | x15df_tbl | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| j_assert | x15df_view | 0 | = | = | = | = | SUCCESSFUL | CREATE_VIEW -> (no child job) |
| j_assert | x15df_op_out | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| j_assert | x15df_op_write | 0 | = | = | = | = | SUCCESSFUL | SCRIPT -> INSERT, UPDATE |
| j_assert | x15df_assert | 0 | = | = | = | = | SUCCESSFUL | CREATE_VIEW -> (no child job) |
| j_assert | x15df_assert | 1 | = | = | = | = | FAILED | SELECT -> (no child job) |
| j_assert | x15df_after_assert | 0 | n/a | n/a | n/a | n/a | SKIPPED |  |
| k_after | x15df_jit | 0 | DIFF | DIFF | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| k_after | x15df_tbl | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
| k_after | x15df_assert | 0 | = | = | = | = | SUCCESSFUL | CREATE_VIEW -> (no child job) |
| k_after | x15df_assert | 1 | = | = | = | = | SUCCESSFUL | SELECT -> (no child job) |
| k_after | x15df_after_assert | 0 | = | = | = | = | SUCCESSFUL | CREATE_TABLE_AS_SELECT -> (no child job) |
