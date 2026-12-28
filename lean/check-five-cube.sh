#!/usr/bin/env bash
# Run in a prepared Lake environment with lake env bash check-five-cube.sh.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
lean --version | grep -F 'version 4.37.1,'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$out"
export LEAN_PATH="$PWD:$LEAN_PATH"
for mod in FiveCube Columns Torsion FiveCubePacking; do
  cp "$src/$mod.lean" .
  sha256sum "$mod.lean"
  lean -j1 -o "$mod.olean" "$mod.lean"
done
names=(FiveCube.{configuration,valid,no_loop,Packed.recover,Packed.independent,packing_count,many_packings,deficit_tail,Face.identifiable,Face.copy,conflict_bound,cube_tail})
echo 'import FiveCubePacking' > Audit.lean
printf '#check %s\n' FiveCube.{configuration,packing_count,deficit_tail,cube_tail} >> Audit.lean
printf '#print axioms %s\n' "${names[@]}" >> Audit.lean
lean -j1 Audit.lean | tee audit.log
for name in "${names[@]}"; do
  line=$(grep -F "'$name' " audit.log)
  case "$line" in
    "'$name' does not depend on any axioms"*) ;;
    "'$name' depends on axioms: ["*"]")
      ax=${line#*[}
      ax=${ax%]}
      for a in ${ax//,/ }; do
        case "$a" in propext|Classical.choice|Quot.sound) ;; *) echo "Unexpected axiom $a"; exit 1 ;; esac
      done ;;
    *) echo "Missing or malformed axiom report for $name"; exit 1 ;;
  esac
done
