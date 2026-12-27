"""Compare the CSV outputs of a fresh study copy with the reference snapshot."""
from pathlib import Path
from hashlib import file_digest
import sys

reference = Path(__file__).resolve().parents[1] / "01-robust-oscillators"
if len(sys.argv) != 2:
    raise SystemExit("Usage: python3 tools/compare.py PATH_TO_RECOMPUTED_STUDY")
actual = Path(sys.argv[1]).resolve()
if actual == reference:
    raise SystemExit("Use a separate, recomputed directory.")

def digest(path):
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()

def tables(root):
    return {p.relative_to(root) for pattern in ("theory/results/*.csv", "spring/data/*.csv",
            "spring/validation/*.csv") for p in root.glob(pattern)}

expected, produced = tables(reference), tables(actual)
diffs = sorted((expected ^ produced) | {n for n in expected & produced
    if digest(reference / n) != digest(actual / n)})
if diffs or len(expected) != 33:
    for n in diffs:
        print("missing" if n not in produced else "extra" if n not in expected else "different", n)
    raise SystemExit("CSV snapshot mismatch")
print("PASS — 33 CSVs match byte for byte (6 theory, 27 spring).")
