# What Dataform sends: shared parts

The record of the Dataform side stands on a branch of its own. This file only tells it what the dbt side already provides.

- **Joining the texts of a job into one script** is stated once for both tools, in `Whole/Joined.lean` and `Whole/Texts.lean`, beside the comparison of texts: `script_joined` says that the script Flowtract joins (`Adapter.scriptText`) is the same (`SameScript`) as any joining of finished texts that agree one by one. What the tool
  puts behind each text (`;`, a line end) enters by the hypothesis `Finished`; `finished_line` and `ended` give it for the usual cases. The texts must be closed: no open quotation or comment (`Whole`).
- `SameText` ignores white space and comments between the parts of a text, and nothing else: the parts themselves are the same character by character, letter case included (`same_parts`).
