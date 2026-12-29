#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Compile every file in a fresh directory and check the axioms of the main results.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
LEAN_PATH="$(lake env printenv LEAN_PATH | tr ':' '\n' | grep '/packages/' | paste -sd:)"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
files=(Hall Boundary Codes Interface Shadow Regular Family Weight Price Bound Asymptotic Numerator Final Cone
  Rank Cell Levels Sym Order Two
  Entropy Tail Activate Law Pairs Template Shape Totals Labels Low Upper Product Dims
  Dense/Jac Dense/LogDet Dense/Tropic Dense/Jensen Dense/Law Dense/Geo Dense/Diag Dense/Curv Dense/Kap Dense/Count Dense/Lev Dense/Coer Dense/Min Dense/Rot Dense/Flux Dense/Prof Dense/Main
  Joined
  Hubs Tails Quasi Tpl Extract Schedule Converse Eventual Repair Blow Direct Loss Rate Ratio)
mkdir "$tmp/Dense"
for f in "${files[@]}" Check; do cp "$f.lean" "$tmp/$f.lean"; done
cd "$tmp"
export LEAN_PATH="$tmp:$LEAN_PATH"
lean --version | tee version.txt; grep -qF '4.37.1' version.txt
if grep -nwE 'sorry|admit|native_decide|axiom|unsafe|implemented_by' ./*.lean ./Dense/*.lean; then echo 'Forbidden word' >&2; exit 1; fi
for f in "${files[@]}"; do
  echo "Compiling $f"
  lean -j1 -o "$f.olean" "$f.lean" | { grep -E 'error|sorry' && exit 1 || true; }
done
lean -j1 Check.lean | tee Check.log
n=$(grep -c '^#print axioms' Check.lean)
test "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' Check.log)" = "$n"
echo "$n statements checked, standard axioms only"
