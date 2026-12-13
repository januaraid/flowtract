// Unsupported candidate for comparison: an action defined with the JavaScript API.
publish("js_defined_table", {
  type: "table",
  schema: "mart",
  description: "A table defined in JavaScript instead of SQLX.",
}).query((ctx) => `SELECT customer_id FROM ${ctx.ref("stg_customers")}`);
