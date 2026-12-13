# Offline reproduction of the build-only statements

B = real `dataform run --build-only --json` (credentials, real warehouse state);
G = graph_builder.js with the declared state; T = unmodified CLI against bq_stub_df.py.

| case | actions compared | G vs B | T vs B | T: requests to the stub | only in B / only offline |
| --- | --- | --- | --- | --- | --- |
| a_absent | 29 | = | = | 23 | - / x15df_after_assert |
| b_present | 29 | ~id | ~id | 23 | - / x15df_after_assert |
| c_nullagain | 4 | = | = | 4 | - / - |
| d_duptarget | 1 | = | = | 1 | - / - |
| e_dupsource | 4 | = | = | 4 | - / - |
| f_empty | 2 | = | = | 2 | - / - |
| g_add | 5 | ~id | ~id | 5 | - / - |
| g_remove | 5 | ~id | ~id | 5 | - / - |
| g_type | 5 | ~id | ~id | 5 | - / - |
| h_fullrefresh | 5 | = | = | 5 | - / - |
| h_override | 1 | = | = | 1 | - / - |
| i_postfail | 2 | = | = | 1 | - / - |
| j_assert | 6 (DIFF: x15df_after_assert) | DIFF | DIFF | 3 | - / - |
| k_after | 4 | = | = | 3 | - / - |
