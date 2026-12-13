// Just-in-time compilation: this function does NOT run at `dataform compile`.
// It runs during `dataform run`, immediately before the action, with a database adapter:
// the SQL text of the action depends on what a query returns at that moment.
publish("x15df_jit", { type: "table", dependencies: ["x15df_src"] }).jitCode(async (jctx) => {
  const res = await jctx.adapter.execute({
    statement: `SELECT COUNT(*) AS n FROM ${jctx.ref("x15df_src")}`,
    rowLimit: 1,
    fetchResults: true,
  });
  const n = JSON.stringify(res.rows);
  return `SELECT k, '${n.replace(/'/g, "")}' AS seen_at_jit_time FROM ${jctx.ref("x15df_src")}`;
});
