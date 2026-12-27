#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
mkdir -p data validation
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
export OPENBLAS_NUM_THREADS=1
python3 sweep.py
python3 tworead.py
python3 metrics.py > data/metrics.log
python3 checks.py
python3 validation/check.py
python3 validation/trace.py
python3 pressure.py > data/stress.log
python3 sensitivity.py > data/sensitivity.log
python3 audit.py > data/audit.log
python3 query.py
python3 bench.py > data/bench.log
python3 validation/physical.py
