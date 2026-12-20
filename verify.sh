#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export PYTHONDONTWRITEBYTECODE=1

echo "== running independent certificate, statement-pin, and GF(2) grid cross-checks (check.py)"
python3 -O check.py

echo "== running separate two-interval C++ small cross-check (check_search.py)"
python3 -B -O check_search.py

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

args=()
for m in Statement Transfer Examples Pack Parity Size Result; do
  args+=(--module "Proof.$m")
  while read -r name; do
    args+=(--theorem "Erdos930.$name")
  done < <(awk '/^theorem / {print $2}' "Proof/$m.lean")
done

python3 scripts/lean_gate.py --root . "${args[@]}"
