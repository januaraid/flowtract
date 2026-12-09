import FlowtractTools

/-! Prints `sha256  path` (raw bytes) for each path listed in the file named by
`FLOWTRACT_HASH_LIST`; `check.sh` compares the output with the system `sha256sum`. -/

open FlowtractTools

#eval show IO Unit from do
  let some lst ← IO.getEnv "FLOWTRACT_HASH_LIST" | throw (IO.userError "FLOWTRACT_HASH_LIST unset")
  for p in ((← IO.FS.readFile lst).replace "\r" "").splitOn "\n" do
    if p != "" then IO.println s!"{Sha256.digest (← IO.FS.readBinFile p)}  {p}"
