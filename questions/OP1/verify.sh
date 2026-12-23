#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_NUM_THREADS=1
echo '544e07d93b3ad457d0e765005e9c604242499581eaf86f43f736fc10f423d76b  questions/Open172.lean' | shasum -a 256 -c -
lean --version
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
build=$(mktemp -d "$PWD/.check.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
mkdir -p "$build/questions/OP1"
for mod in questions/Open172 questions/OP1/{Algebra,Bounds,CompressionGap,Sharpness}; do
  echo "Compiling $mod"
  lean -j1 -DwarningAsError=true -o "$build/$mod.olean" "$mod.lean"
done
cat > "$build/Audit.lean" <<'LEAN'
import questions.OP1.Sharpness
example : Open172.CompressionGap := OP1Proof.op1
open Open172
example {a b c s r : ℝ} (hyp : strip a b c s) :
    (∀ d : ℕ, 0 < d → uniformBound a b c s r d) ↔
    r ≤ min ((top a b c)^2 - s^4) (a*gap a b c - 2*((b+c)/2)^2) :=
  OP1Proof.optimal_gap hyp
#check OP1Proof.optimal_gap
#print axioms OP1Proof.op1
#print axioms OP1Proof.sharp
#print axioms OP1Proof.residual_ceiling
#print axioms OP1Proof.threshold
#print axioms OP1Proof.linear_ceiling
#print axioms OP1Proof.penalties_iff
#print axioms OP1Proof.optimal_gap
LEAN
lean -j1 -DwarningAsError=true "$build/Audit.lean" | tee "$build/report"
for thm in op1 sharp residual_ceiling threshold linear_ceiling penalties_iff optimal_gap; do
  grep -Fxq "'OP1Proof.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/report"
done
echo "Verified."
