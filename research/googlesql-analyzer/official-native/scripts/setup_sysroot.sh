#!/usr/bin/env bash
# Development aid for a machine WITHOUT root and without libc6-dev: unpack the C library headers and
# start files of Ubuntu 22.04 into a directory of the user and use it as a sysroot of the build.
# On a normal build machine `apt-get install build-essential` replaces this script.
# usage: setup_sysroot.sh <dir>
set -euo pipefail
mkdir -p "$1/debs" "$1/root"; cd "$1/debs"
U=http://archive.ubuntu.com/ubuntu/pool/main
for f in g/glibc/libc6-dev_2.35-0ubuntu3_amd64.deb g/glibc/libc6_2.35-0ubuntu3_amd64.deb \
         l/linux/linux-libc-dev_5.15.0-25.25_amd64.deb libx/libxcrypt/libcrypt-dev_4.4.27-1_amd64.deb \
         g/gcc-12/libgcc-s1_12-20220319-1ubuntu1_amd64.deb; do
  [ -f "$(basename "$f")" ] || curl -fsSL -O "$U/$f"
done
for d in *.deb; do dpkg -x "$d" ../root; done
sha256sum *.deb
ls ../root ../root/usr/lib/x86_64-linux-gnu | head -40
