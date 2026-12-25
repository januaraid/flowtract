# Bounds on the cost of code that runs: a study

Not a part of the product; nothing in the product depends on it. `lake build` here checks everything.

- `Cost/` knows nothing of Flowtract: counting in a monad (`Count`), a cost function made from a definition (`Derive`),
  whether the program runs a definition itself (`Runs`), who calls an expensive function in the compiled code (`Reach`; no bound).
- `OnFlowtract/` applies it to definitions of the product: the search of a reading (`Splits`, `ParseWork`, the earlier
  search in `SplitsOld`), the blocks of SHA-256 (`Blocks`), the words of a term (`Tokens`), views put in place (`Unfolded`, `Calls`).

What is trusted stands at the head of each file.
