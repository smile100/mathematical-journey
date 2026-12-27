#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p results fig
proof(){
    bash lean/verify.sh "$1" | tee results/lean.log
}
experiments(){
    python3 src/compare.py
    python3 src/check.py | tee results/check.log
    for test in challenge randomized refine clock hold; do
        python3 -u "src/${test}.py" | tee "results/${test}.log"
    done
    python3 src/figures.py
}
verify_tables(){
    python3 src/check.py
    python3 src/audit.py | tee results/audit.log
}
paper(){
    for doc in DriveLab-07 DriveLab-07-Supplement; do
        for pass in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error "$doc.tex" > "$doc.buildlog"; done
    done
}
case "${1:-check}" in
    check) verify_tables ;;
    proof) proof "${2:-lake}" ;;
    experiments) experiments ;;
    paper) paper ;;
    all) proof "${2:-lake}"; experiments; verify_tables; paper ;;
    *) echo "Usage: bash reproduce.sh {check|proof|experiments|paper|all} [lake|local]";exit 2 ;;
esac
