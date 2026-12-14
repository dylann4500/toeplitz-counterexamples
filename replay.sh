#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${FINQUIRY_CHECK:=lean-check}"
python3 verify.py
mkdir -p .lake/build/lib/lean
lake env lean -o .lake/build/lib/lean/Toeplitz.olean Toeplitz.lean
"$FINQUIRY_CHECK" Toeplitz.lean
lake env leanchecker -v Toeplitz
out=.lake/toeplitz-proof.jsonl
lake env leanexport Toeplitz -- Toeplitz.theorem9_false Toeplitz.family \
  Toeplitz.growing_family Toeplitz.nine Toeplitz.twelve Toeplitz.infinite_family \
  Toeplitz.landmarks > "$out"
test -s "$out"
grep -q '"theorem9_false"' "$out"
lake env leanchecker --from-export "$out"
lake env nanoda_bin nanoda.json < "$out" | tee .lake/nanoda-check.txt
grep -Eq 'Checked [1-9][0-9]* declarations with no errors' .lake/nanoda-check.txt
