// An action defined in JavaScript: the query text is produced by code at compile time.
publish("x15df_js", { type: "incremental", uniqueKey: ["k"] }).query(
  (ctx) => `SELECT k, UPPER(v) AS v, w FROM ${ctx.ref("x15df_src")} ${ctx.when(ctx.incremental(), "WHERE k > 0")}`
);
