# Scratch-directory guard for the verification scripts (sourced). F0.1 follow-up.
#
#   scratch_claim <dir> [default]   make <dir> a Flowtract scratch directory, or refuse (return 2)
#   scratch_reset <dir> [default]   scratch_claim, then remove everything in it except the marker
#
# The scripts delete and recreate fixed-name subdirectories of their temporary directory. A
# temporary directory given by the user is therefore never trusted blindly: it is accepted only
# if it does not exist yet, is empty, or already carries the marker file `.flowtract-scratch`
# written by an earlier claim. An existing non-empty directory without the marker is refused, so
# a mistyped path (a home directory, a project) is never deleted recursively. Also refused: a
# symbolic link, a non-directory, the filesystem root, $HOME, and any directory that contains or
# lies inside the Git repository of this tree.
# `default` as second argument marks the script's own built-in default path (not chosen by the
# user); only then an existing unmarked directory is adopted.
SCRATCH_MARKER=".flowtract-scratch"

scratch_claim() {
  local d="${1:-}" how="${2:-}" abs repo home made=0
  sc_refuse() { echo "scratch: $1 (refused)" >&2; [ "$made" = 1 ] && rmdir "$d" 2>/dev/null; return 2; }
  [ -n "$d" ] || { echo "scratch: empty directory path" >&2; return 2; }
  if [ -L "$d" ]; then echo "scratch: $d is a symbolic link (refused)" >&2; return 2; fi
  if [ -e "$d" ] && [ ! -d "$d" ]; then echo "scratch: $d is not a directory (refused)" >&2; return 2; fi
  [ -d "$d" ] || made=1
  mkdir -p "$d" || { echo "scratch: cannot create $d" >&2; return 2; }
  abs="$(cd "$d" && pwd -P)" || return 2
  home="$(cd "${HOME:-/nonexistent}" 2>/dev/null && pwd -P || true)"
  if [ "$abs" = / ] || [ -z "$abs" ] || { [ -n "$home" ] && [ "$abs" = "$home" ]; }; then
    sc_refuse "$d resolves to $abs"; return 2
  fi
  repo="$(git rev-parse --show-toplevel 2>/dev/null || true)"
  if [ -n "$repo" ]; then
    repo="$(cd "$repo" && pwd -P)"
    case "$abs/" in "$repo"/*) sc_refuse "$d lies inside the repository $repo"; return 2;; esac
    case "$repo/" in "$abs"/*) sc_refuse "$d contains the repository $repo"; return 2;; esac
  fi
  [ -f "$d/$SCRATCH_MARKER" ] && return 0
  if [ -z "$(ls -A "$d")" ] || [ "$how" = default ]; then
    echo "flowtract verification scratch directory (contents are deleted by the scripts)" > "$d/$SCRATCH_MARKER" || return 2
    return 0
  fi
  echo "scratch: $d exists, is not empty and is not a Flowtract scratch directory (no $SCRATCH_MARKER); refusing to delete in it. Use a new or empty directory." >&2
  return 2
}

scratch_reset() {
  local d="${1:-}"
  scratch_claim "$@" || return 2
  find "$d" -mindepth 1 -maxdepth 1 ! -name "$SCRATCH_MARKER" -exec rm -rf {} + || return 2
}

# scratch_tmp <userValue-or-empty> <defaultPath> -> sets SCRATCH_DIR and SCRATCH_HOW
scratch_tmp() {
  if [ -n "${1:-}" ]; then SCRATCH_DIR="$1"; SCRATCH_HOW=user; else SCRATCH_DIR="$2"; SCRATCH_HOW=default; fi
}
