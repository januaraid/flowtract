// The column list of the schema-change probes is chosen at COMPILE time by --vars=shape=...
function cols() {
  switch (dataform.projectConfig.vars.shape) {
    case "add": return "k, v, w, CAST(w * 2 AS INT64) AS x";
    case "remove": return "k, v";
    case "type": return "k, v, CAST(w AS STRING) AS w";
    default: return "k, v, w";
  }
}
module.exports = { cols };
