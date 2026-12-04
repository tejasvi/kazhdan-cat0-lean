#!/bin/bash
# Serialised Lean build for the paper (one heavy build at a time), nice 19, single-threaded.
# Usage: scripts/build.sh [target ...]   (default: PaperIII)
cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
targets="${@:-PaperIII}"
exec flock /tmp/paper3_lean_build.lock nice -n 19 lake build $targets
