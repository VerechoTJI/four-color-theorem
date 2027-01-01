#!/usr/bin/env bash
# Run the same checks locally and on GitHub. Lake validates restored traces
# against the source tree and rebuilds missing or changed dependencies.
set -euo pipefail
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}

python3 -B scripts/sources.py
# Lean normally issues only a warning for an unfinished proof.
lake build --wfail FourColorTheorem Research
lake env lean -DwarningAsError=true --run Verify.lean
python3 -B scripts/configurations.py --check verification/configurations.csv

results=$(mktemp -d)
trap 'rm -rf -- "$results"' EXIT
lake env lean -DwarningAsError=true CheckProofs.lean | tee "$results/checks.txt"
diff -u verification/checks.txt "$results/checks.txt"
lake env lean -DwarningAsError=true CheckSolver.lean | tee "$results/solver.txt"
diff -u verification/solver.txt "$results/solver.txt"

lake env lean -DwarningAsError=true --run CheckPaint.lean > "$results/examples.json"
python3 -B scripts/examples.py "$results/examples.json"
lake env lean -DwarningAsError=true --run CheckConfiguration.lean > "$results/first-configuration.json"
python3 -B scripts/first_configuration.py "$results/first-configuration.json"
