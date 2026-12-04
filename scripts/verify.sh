#!/usr/bin/env bash
set -euo pipefail

LEAN_FILES=(
  "VonKoch/Defs.lean"
  "VonKoch/AbelSummation.lean"
  "VonKoch/MellinTransform.lean"
  "VonKoch/Necessity.lean"
  "VonKoch/EulerMaclaurinZeta.lean"
  "VonKoch/RectResidue.lean"
  "VonKoch/SmoothedPerron.lean"
  "VonKoch/ZeroCountAndLogDeriv.lean"
  "VonKoch/Sufficiency.lean"
  "VonKoch.lean"
)

echo "=== [1/5] Toolchain and Lake Build ==="
lean --version
lake --version
lake build

echo ""
echo "=== [2/5] Strict Compiler Check (-DwarningAsError=true) ==="
for f in "${LEAN_FILES[@]}"; do
  echo "Checking ${f}..."
  lake env lean -DwarningAsError=true "${f}"
done

echo ""
echo "=== [3/5] Theorem Signatures & Axiom Audit ==="
lake env lean --stdin <<'EOF'
import VonKoch

#check VonKoch.von_koch_elementary_equiv
#check VonKoch.von_koch_necessity
#check VonKoch.von_koch_sufficiency
#check VonKoch.von_koch_equivalence
#check VonKoch.zero_count_bound_unconditional
#check VonKoch.psiBound_of_riemannHypothesis
#check VonKoch.kochBound_of_riemannHypothesis
#check VonKoch.riemannZeta_ne_zero_of_real

#print axioms VonKoch.von_koch_elementary_equiv
#print axioms VonKoch.von_koch_necessity
#print axioms VonKoch.von_koch_sufficiency
#print axioms VonKoch.von_koch_equivalence
#print axioms VonKoch.zero_count_bound_unconditional
#print axioms VonKoch.psiBound_of_riemannHypothesis
#print axioms VonKoch.kochBound_of_riemannHypothesis
#print axioms VonKoch.riemannZeta_ne_zero_of_real
EOF

echo ""
echo "=== [4/5] Cheat-Scan (sorry/admit/axiom/unsafe/implemented_by/native_decide/partial/ring_nf/nlinarith) ==="
grep -rnE "sorry|admit|^\s*axiom\b|unsafe|implemented_by|native_decide|partial|ring_nf|nlinarith" VonKoch.lean VonKoch/ || true

echo ""
echo "=== [5/5] Source SHA-256 Checksums ==="
sha256sum "${LEAN_FILES[@]}"
