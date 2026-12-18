#!/usr/bin/env bash
# Network-only public preparation; never pass a project folder here.
set -euo pipefail
kit=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
if [[ $# != 1 || $1 != /* || $1 == *:* || $1 == *$'\n'* ]]; then
  echo 'use one absolute, nonexistent WORK directory with an existing parent' >&2; exit 2
fi
parent=$(realpath -e -- "$(dirname -- "$1")")
work="$parent/$(basename -- "$1")"
[[ "$1" == "$work" && ! -e "$work" && ! -L "$work" ]]
[[ $(uname -s)/$(uname -m) == Linux/x86_64 ]]
mkdir -m 700 -- "$work"
mkdir -m 700 -- "$work/downloads"
cd -- "$work/downloads"
curl_opts=(-fLsS --retry 2 --connect-timeout 15)
get() { curl "${curl_opts[@]}" -- "$1" >"$2.part"; mv -- "$2.part" "$2"; }
get https://github.com/leanprover/lean4/releases/download/v4.16.0/lean-4.16.0-linux.tar.zst lean.tar.zst
printf '%s  lean.tar.zst\n' cdd31f1064783fff163be53e285722102f16767e65e6fb7f7cb1c232514e0c3a | sha256sum -c -
get https://codeload.github.com/leanprover-community/mathlib4/tar.gz/refs/tags/v4.16.0 mathlib.tar.gz
tail -n +2 "$kit/packages.tsv" | while IFS=$'\t' read -r pkg rev repo url; do get "$url" "$pkg.tar.gz"; done
get https://github.com/digama0/leangz/releases/download/v0.1.14/leantar-v0.1.14-x86_64-unknown-linux-musl.tar.gz leantar-0.1.14.tar.gz
sha256sum -c "$kit/public-archives.sha256"
tar --zstd -xf lean.tar.zst -C "$work"
tar -xf mathlib.tar.gz -C "$work"
mkdir -- "$work/leantar"
tar --strip-components=1 -xf leantar-0.1.14.tar.gz -C "$work/leantar"
L="$work/lean-4.16.0-linux"; M="$work/mathlib4-4.16.0"
[[ -x "$L/bin/lean" && -x "$work/leantar/leantar" ]]
printf '%s  %s\n' c1156e9f4acc159b36e18edf02b9dd8b1b6babdef6461c9c81851378ac854929 "$L/bin/lean" | sha256sum -c -
cmp -- "$M/lake-manifest.json" "$kit/mathlib-manifest.lock.json"
mkdir -p -- "$M/.lake/packages" "$work/public-home" "$work/public-xdg"
while IFS=$'\t' read -r pkg rev repo url; do
  mkdir -- "$M/.lake/packages/$pkg"
  tar --strip-components=1 -xf "$pkg.tar.gz" -C "$M/.lake/packages/$pkg"
done < <(tail -n +2 "$kit/packages.tsv")
cd -- "$M"
# Populate only the public tree used by the original release setup.
export PATH="$L/bin:$work/leantar:/usr/bin:/bin"
export HOME="$work/public-home" XDG_CACHE_HOME="$work/public-xdg"
unset LEAN_SRC_PATH LEAN_SYSROOT LEAN_PLUGIN_PATH MATHLIB_CACHE_SAS MATHLIB_CACHE_S3_TOKEN
export LEAN_PATH=.:.lake/build/lib
for dir in .lake/packages/*; do LEAN_PATH="$LEAN_PATH:$dir/.lake/build/lib"; done
test "$(command -v lean)" = "$L/bin/lean"
lean --version
leantar --version
for f in IO Hashing Requests; do lean -o "Cache/$f.olean" "Cache/$f.lean"; done
for n in 85 86 87; do
  cp -- "$kit/Get$n.lean" "R163PublicGet$n.lean"
  lean --run "R163PublicGet$n.lean"
done
python3 -I -S -B "$kit/preflight_public.py" verify --lean "$L/bin/lean" --mathlib "$M"
