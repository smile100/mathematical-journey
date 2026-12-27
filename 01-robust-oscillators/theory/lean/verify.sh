#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-lake}" == "local" ]]; then
 runner=(lean)
else
 lake update
 lake exe cache get
 runner=(lake env lean)
fi
export LEAN_PATH=".:${LEAN_PATH:-}"
if grep -Enw 'sorry|admit|axiom|native_decide|unsafe' *.lean; then exit 2; fi
"${runner[@]}" --version
for f in Unequal Kernel Gain Obstruction Convolution OneSign Critical Alias Floor Varying Boundary Curvature Speed Clip Weighted RateBase Profile Physical Amp Lower Upper Threshold Numeric Example Noise NoiseShell Horizon Readout PeakTwo Attain Mass ArcDefs Arc CapRoot Branch Cross LastZero Witness Saddle Formula Balanced Envelope Counter Contact Select Realize Optimal ReadoutPulse NullBound Saturation Energy Hold; do
 echo "Checking $f"
 "${runner[@]}" -o "$f.olean" "$f.lean"
done
