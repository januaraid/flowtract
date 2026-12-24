#!/bin/sh
# Installs a development build of Flowtract for the current user, on Linux x86_64 and macOS arm64.
#
#   sh install.sh [--version <v>] [--from <directory>]   install this version, or change to it
#   sh install.sh --uninstall [--version <v>] [--all]    remove Flowtract, or one version of it
#
# --version    0.1.0-dev.5, or v0.1.0-dev.5. The script of a release installs that release if this is left out.
# --from       take the archive and its file .sha256 from this directory instead of fetching them.
# --all        with --uninstall: also the Lean toolchain that `flowtract setup` put beside Flowtract.
#
# It fetches the archive and its .sha256 from the release page with curl, compares them, and unpacks. It
# writes below one directory only: $FLOWTRACT_HOME, otherwise ~/.local/share/flowtract
#   versions/<v>/   one directory per version; earlier versions stay until they are removed
#   current         a link to the version in use
# Uninstalling removes only what this script or `flowtract setup` made, and names what it leaves: a version
# directory with VERSION and bin/flowtract, a directory with the mark of either, the link `current` to a version.
# It needs no administrator rights and changes no start-up file of a shell: it prints the line to add. A
# version that is there is not fetched again. A failure leaves the version in use as it was.
set -eu

release=""   # the version of the release this script was published with (scripts/release_check.py writes it)
repository=https://github.com/januaraid/flowtract

fail() { printf 'install.sh: %s\n' "$*" >&2; exit 1; }

version=$release from="" uninstall=no all=no named=no
while [ $# -gt 0 ]; do
  case $1 in
    --version) [ $# -gt 1 ] || fail "--version needs a value"; version=${2#v}; named=yes; shift 2 ;;
    --from) [ $# -gt 1 ] || fail "--from needs a value"; from=$2; shift 2 ;;
    --uninstall) uninstall=yes; shift ;;
    --all) all=yes; shift ;;
    -h|--help) sed -n '2,/^set -eu/{/^#/s/^# \{0,1\}//p;}' "$0"; exit 0 ;;
    *) fail "unknown option: $1 (sh install.sh --help)" ;;
  esac
done
home=${FLOWTRACT_HOME:-${HOME:?the environment names no home directory}/.local/share/flowtract}
case $home in /?*) ;; *) fail "FLOWTRACT_HOME is not an absolute path: $home" ;; esac
versions=$home/versions current=$home/current
# what is recognised as ours; a link never is, except `current`
is_name() { printf '%s\n' "$1" | grep -Eqx '[0-9]+\.[0-9]+\.[0-9]+(-dev\.[0-9]+)?'; }
is_version() { [ ! -L "$1" ] && [ -f "$1/VERSION" ] && [ -f "$1/bin/flowtract" ] && is_name "${1##*/}"; }
is_marked() { [ ! -L "$1" ] && { [ -f "$1/.made-by-flowtract-setup" ] || [ -f "$1/.made-by-flowtract-install" ]; }; }
there() { [ -e "$1" ] || [ -L "$1" ]; }

[ -z "$version" ] || is_name "$version" || fail "not a version: $version"
used=""
if there "$current"; then
  used=$(readlink "$current" 2>/dev/null || true)
  case $used in versions/*) is_name "${used#versions/}" || used="" ;; *) used="" ;; esac
  [ -n "$used" ] || [ "$uninstall" = yes ] || fail "$current is there and is not the link this script makes; nothing was changed"
fi

if [ "$uninstall" = yes ]; then
  if [ "$named" = yes ]; then
    [ "$all" = no ] || fail "--all removes everything; leave --version out"
    [ "$used" != "versions/$version" ] || fail "version $version is the one in use; change to another one first, or leave --version out to remove all"
    there "$versions/$version" || fail "version $version is not installed in $versions"
    is_version "$versions/$version" || fail "$versions/$version is not a version this script installed; nothing was removed"
    rm -rf "${versions:?}/$version"
    echo "removed: $versions/$version"
    exit 0
  fi
  # removes $2 if the test $1 says that it is ours
  take() {
    there "$2" || return 0
    if "$1" "$2"; then
      # the mark goes last, so that what an interrupted run leaves is still recognised
      if is_marked "$2"; then find "$2" -mindepth 1 -maxdepth 1 ! -name '.made-by-flowtract-*' -exec rm -rf {} +; fi
      rm -rf "$2"; echo "removed: $2"
    else echo "left: $2 (not made by this script or flowtract setup)"; fi
  }
  is_used() { [ -n "$used" ]; }
  is_lock() { [ ! -L "$1" ] && [ -f "$1" ] && [ ! -s "$1" ]; }
  take is_used "$current"
  for d in "$versions"/.flowtract-new-*; do take is_marked "$d"; done
  for d in "$versions"/*; do take is_version "$d"; done
  rmdir "$versions" 2>/dev/null || true
  if [ "$all" = yes ]; then
    for d in "$home/toolchains"/* "$home/flowtract-setup-work"; do take is_marked "$d"; done
    take is_lock "$home/flowtract-setup.lock"
    rmdir "$home/toolchains" 2>/dev/null || true
  elif [ -d "$home/toolchains" ]; then
    echo "left: $home/toolchains, the Lean toolchain of flowtract setup (--uninstall --all removes it too)"
  fi
  rmdir "$home" 2>/dev/null || true
  echo "If you added $current/bin to the search path in a start-up file of your shell, take that line out."
  exit 0
fi
[ "$all" = no ] || fail "--all belongs to --uninstall"
[ -n "$version" ] || fail "name the version: sh install.sh --version <v> (the versions: $repository/releases)"

case $(uname -s)/$(uname -m) in
  Linux/x86_64) target=linux-x86_64 ;;
  Darwin/arm64) target=macos-arm64 ;;
  *) fail "there is no build for $(uname -s) $(uname -m); there are Linux x86_64, macOS arm64 and, by install.ps1, Windows x86_64" ;;
esac
top=flowtract-$version-$target archive=flowtract-$version-$target.tar.gz

if [ -x "$versions/$version/bin/flowtract" ]; then
  echo "version $version is there already; nothing is fetched"
else
  [ ! -e "$versions/$version" ] || fail "$versions/$version is there and is not complete; look at it, remove it and try again"
  mkdir -p "$versions"
  # what a run that was killed left here more than a day ago (a younger one may belong to a run going on now)
  for d in "$versions"/.flowtract-new-*; do
    if is_marked "$d" && [ -n "$(find "$d" -prune -mtime +0)" ]; then rm -rf "$d"; fi
  done
  work=$(mktemp -d "$versions/.flowtract-new-XXXXXX")
  trap 'rm -rf "$work"' EXIT
  trap 'exit 1' HUP INT TERM
  : >"$work/.made-by-flowtract-install"
  for file in "$archive.sha256" "$archive"; do
    if [ -n "$from" ]; then
      cp "$from/$file" "$work/$file" || fail "$from has no $file"
    else
      echo "fetching $repository/releases/download/v$version/$file"
      curl --proto '=https' --tlsv1.2 -fSL --retry 3 --progress-bar -o "$work/$file" "$repository/releases/download/v$version/$file" ||
        fail "$file could not be fetched. Is there a release v$version ($repository/releases)? Nothing was installed"
    fi
  done
  stated=$(awk 'NR == 1 { print $1 }' "$work/$archive.sha256")
  if command -v sha256sum >/dev/null 2>&1; then got=$(sha256sum <"$work/$archive"); else got=$(shasum -a 256 <"$work/$archive"); fi
  got=${got%% *}
  [ "${#stated}" = 64 ] && [ "$got" = "$stated" ] || fail "the SHA-256 of $archive is $got, published is $stated. Nothing was installed; fetch it again, and do not use the file if it differs once more"
  echo "SHA-256 as published: $got"
  tar -xzf "$work/$archive" -C "$work" || fail "$archive could not be unpacked; is there room for about 1 GB in $home?"
  [ -x "$work/$top/bin/flowtract" ] || fail "$archive does not contain $top/bin/flowtract"
  # macOS does not start an unsigned program with the mark a browser leaves; it opens a dialog and waits
  if [ "$target" = macos-arm64 ] && xattr -p com.apple.quarantine "$work/$top/bin/flowtract" >/dev/null 2>&1; then
    fail "$archive carries the quarantine mark of macOS (it was fetched with a browser), and its programs are not signed by a registered developer. Nothing was installed. Leave --from out, so that curl fetches it; or take the mark off this one file, whose SHA-256 is the published one, and try again: xattr -d com.apple.quarantine \"$from/$archive\""
  fi
  # before it is put in its place: does this system start it?
  "$work/$top/bin/flowtract" --version >/dev/null || fail "this system does not start the program; the message is above. Nothing was installed"
  # another run may have put it there meanwhile: then that one is used (mv would move this one into it)
  if ! there "$versions/$version"; then
    mv "$work/$top" "$versions/$version" 2>/dev/null || is_version "$versions/$version" || fail "$versions/$version could not be made"
    rm -rf "${versions:?}/$version/$top"
  fi
  is_version "$versions/$version" || fail "$versions/$version is not complete; look at it, remove it and try again"
fi

# (it can fail while another run makes the same link)
[ "$used" = "versions/$version" ] || ln -sfn "versions/$version" "$current" || [ "$(readlink "$current")" = "versions/$version" ] || fail "$current could not be made"
"$current/bin/flowtract" --version
echo
[ -z "$used" ] || [ "$used" = "versions/$version" ] || echo "Before, ${used#versions/} was in use. It stays; to remove it: sh install.sh --uninstall --version ${used#versions/}"
echo "Installed in $versions/$version. Nothing else was changed. For this session, and in the start-up file of your shell to keep it:"
echo "  export PATH=\"$current/bin:\$PATH\""
[ -z "${FLOWTRACT_HOME:-}" ] || echo "  export FLOWTRACT_HOME=\"$home\"    (as now; without it a later flowtract does not find the toolchain)"
echo "Then, once: flowtract setup"
