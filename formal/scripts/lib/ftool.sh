# Shared runner for FlowtractTools metaprograms (sourced; run from a formal/ tree).
#
#   ftool <script.lean> [args...]
#
# F0.1 / OPT-05: FlowtractTools is built with `precompileModules = true`, so every tools module
# also has a native shared library. `ftool` loads them with `--load-dynlib`, and the Lean
# interpreter then runs the native code of the tooling (fingerprints, SHA-256, ledgers) instead
# of interpreting its IR. The output must be byte-identical to the interpreted run; the phase
# mode of scripts/verify.sh checks this differentially (FLOWTRACT_NATIVE=0 vs native).
#
# Fail closed: if the set of tools modules is not exactly the expected one, or a native library
# is missing, ftool exits 2 instead of silently falling back to the interpreter.
# FLOWTRACT_NATIVE=0 forces the interpreted path (reference for the differential check).
FTOOL_MODULES="Sha256 Fingerprint Ledger Bridge"   # dependency order

ftool() {
  local dl=() m f c have want
  if [ "${FLOWTRACT_NATIVE:-1}" != 0 ]; then
    # freshness: lake rebuilds the tools (olean and native library together) if any input changed
    lake build FlowtractTools > /dev/null 2>&1 || { echo "ftool: lake build FlowtractTools failed" >&2; return 2; }
    have="$(for c in FlowtractTools/*.lean; do echo "$c"; done | sed -E 's#.*/##; s#\.lean$##' | sort | tr '
' ' ')"
    want="$(tr ' ' '
' <<<"$FTOOL_MODULES" | sed '/^$/d' | sort | tr '
' ' ')"
    if [ "$have" != "$want" ]; then
      echo "ftool: FlowtractTools modules [$have] differ from the native list [$want] (update scripts/lib/ftool.sh)" >&2
      return 2
    fi
    for m in $FTOOL_MODULES; do
      f=""
      for c in .lake/build/lib/lean/*FlowtractTools_"$m".dll .lake/build/lib/lean/*FlowtractTools_"$m".so                .lake/build/lib/lean/*FlowtractTools_"$m".dylib; do
        if [ -f "$c" ]; then f="$c"; break; fi
      done
      if [ -z "$f" ]; then
        echo "ftool: native library of FlowtractTools.$m missing" >&2
        return 2
      fi
      dl+=("--load-dynlib=$f")
    done
  fi
  lake env lean "${dl[@]}" "$@"
}
