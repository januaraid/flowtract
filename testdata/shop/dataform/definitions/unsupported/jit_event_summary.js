// Unsupported: a table compiled at run time (just-in-time compilation). The function does
// not run at `dataform compile`; it runs during `dataform run`, immediately before the
// action, and the SQL text depends on what a query returns at that moment. The compile
// result therefore holds no query for this table.
publish("jit_event_summary", {
  type: "table",
  schema: "mart",
  dependencies: ["order_events_log"],
}).jitCode(async (jctx) => {
  const res = await jctx.adapter.execute({
    statement: `SELECT DISTINCT event_type FROM ${jctx.ref("order_events_log")}`,
    rowLimit: 100,
    fetchResults: true,
  });
  const columns = res.rows.map((r) => `COUNTIF(event_type = '${String(r.event_type).replace(/'/g, "")}')`).join(", ");
  return `SELECT order_id, ${columns || "0"} FROM ${jctx.ref("order_events_log")} GROUP BY order_id`;
});
