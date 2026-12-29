#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Build the project from the pinned sources and print the axioms of the theorems.
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean --version | grep -F '4.37.1'
grep -qF '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf' lake-manifest.json
if grep -nwE 'sorry|admit|native_decide|axiom|unsafe|implemented_by' ./*.lean Covers/*.lean Dense/*.lean; then
  echo 'Forbidden word' >&2; exit 1
fi
lake build 2>&1 | grep -v 'designed for use with the module system'
lake env lean Check.lean | tee .lake/axioms.log
n=$(grep -c '^#print axioms' Check.lean)
test "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' .lake/axioms.log)" = "$n"
echo "$n statements checked, standard axioms only"
