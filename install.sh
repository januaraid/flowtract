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
[ -z "$version" ] || printf '%s\n' "$version" | grep -Eqx '[0-9]+\.[0-9]+\.[0-9]+(-dev\.[0-9]+)?' || fail "not a version: $version"

home=${FLOWTRACT_HOME:-${HOME:?the environment names no home directory}/.local/share/flowtract}
case $home in /?*) ;; *) fail "FLOWTRACT_HOME is not an absolute path: $home" ;; esac
versions=$home/versions current=$home/current
[ ! -e "$current" ] || [ -L "$current" ] || fail "$current is there and is not the link this script makes; nothing was changed"
used=$(readlink "$current" 2>/dev/null || true)

if [ "$uninstall" = yes ]; then
  if [ "$named" = yes ]; then
    [ "$all" = no ] || fail "--all removes everything; leave --version out"
    [ "$used" != "versions/$version" ] || fail "version $version is the one in use; change to another one first, or leave --version out to remove all"
    [ -d "$versions/$version" ] || fail "version $version is not installed in $versions"
    rm -rf "${versions:?}/$version"
    echo "removed: $versions/$version"
    exit 0
  fi
  rm -f "$current"
  rm -rf "${versions:?}"
  echo "removed: $versions and $current"
  if [ "$all" = yes ]; then
    rm -rf "${home:?}/toolchains" "${home:?}/setup" "${home:?}/setup.lock"
    echo "removed: $home/toolchains"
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
  work=$(mktemp -d "$versions/.new-XXXXXX")
  trap 'rm -rf "$work"' EXIT
  trap 'exit 1' HUP INT TERM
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
  mv "$work/$top" "$versions/$version"
fi

ln -sfn "versions/$version" "$current"
"$current/bin/flowtract" --version
echo
[ -z "$used" ] || [ "$used" = "versions/$version" ] || echo "Before, ${used#versions/} was in use. It stays; to remove it: sh install.sh --uninstall --version ${used#versions/}"
echo "Installed in $versions/$version. Nothing else was changed. For this session, and in the start-up file of your shell to keep it:"
echo "  export PATH=\"$current/bin:\$PATH\""
echo "Then, once: flowtract setup"
