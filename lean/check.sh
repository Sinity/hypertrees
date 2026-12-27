#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Compile every file in a fresh directory and check the axioms of the main results.
# Run in the pinned Lake environment with Mathlib available.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp "$here"/*.lean "$tmp/"
if [[ -z "${LEAN_PATH:-}" ]]; then
  cd "$here"
  LEAN_PATH="$(lake env printenv LEAN_PATH)"
  PATH="$(lake env printenv PATH)"
fi
export LEAN_PATH="$tmp:$LEAN_PATH" PATH
test "$(lean --version | cut -d' ' -f3 | tr -d ,)" = '4.37.1'
cd "$tmp"
if grep -nwE 'sorry|admit|native_decide|axiom' ./*.lean; then echo 'Forbidden word' >&2; exit 1; fi
for file in Hall Columns Extension Codes Boundary Count Torsion FiveCube; do
  echo "Compiling $file"
  lean -j1 -o "$file.olean" "$file.lean"
done
lean -j1 Check.lean | tee Check.log
python3 -I - "$tmp" <<'PY'
from pathlib import Path
import re, sys
d = Path(sys.argv[1])
expected = re.findall(r"^#print axioms (\S+)", (d / "Check.lean").read_text(), re.M)
log = (d / "Check.log").read_text()
got = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log))
none = set(re.findall(r"'([^']+)' does not depend on any axioms", log))
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in expected:
    if name not in none and (name not in got or set(re.split(r",\s*", got[name])) - allowed):
        raise SystemExit(f"Missing or unexpected axioms: {name}")
print(f"{len(expected)} statements checked, standard axioms only")
PY
