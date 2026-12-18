#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
root=$(pwd -P)
work=$(realpath -e "${1:?absolute public dependency directory}")
new=${2:?new absolute output path}
[[ "$new" == /* && ! -e "$new" && ! -L "$new" ]]
export PATH="$work/lean-4.16.0-linux/bin:/usr/bin:/bin"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN_PLUGIN_PATH
ml="$work/mathlib4-4.16.0"
unshare -Urn -- python3 -I -S -B public-kit/preflight_public.py verify --lean "$work/lean-4.16.0-linux/bin/lean" --mathlib "$ml"
log=$(mktemp)
echo "Driver log $log"
python3 -I -S -B -X utf8 cold160/cold_all.py "$root" "$root/R76.zip" "$ml" "$new" --r160-sha256 0d308382298168f072849f02b4d13e51422d5a2fc6ac2622ad0b71bff2b51cee --mode "${3:-full}" | tee "$log"
if [[ "${3:-full}" == preflight ]]; then grep -Fx R160_PREFLIGHT_PASS "$log"; exit; fi
grep -Fx R160_COLD_FULL_PASS "$log"
sha=$(awk '/^receipt SHA-256 /{print $3}' "$log")
[[ $sha =~ ^[a-f0-9]{64}$ ]]
python3 -I -S -B cold160/verify_logs.py "$new" --receipt-sha256 "$sha"
