"""Offline artifact audit for release 0.1.0, using only the Python standard library."""
import collections
import csv
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "01-robust-oscillators"
THEORY = PROJECT / "theory"
DATA = PROJECT / "spring" / "data"


def require(ok, message):
    if not ok:
        raise SystemExit("FAIL — " + str(message))


def manifest(directory):
    files = []
    for line in (directory / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = directory / name
        require(path.resolve().is_relative_to(directory) and not path.is_symlink(), name)
        with path.open("rb") as stream:
            require(hashlib.file_digest(stream, "sha256").hexdigest() == digest, name)
        files.append(name)
    require(len(set(files)) == len(files) and files, "Invalid manifest")
    return files


def sources():
    folder = THEORY / "lean"
    conf = tomllib.loads((folder / "lakefile.toml").read_text(encoding="utf-8"))
    names = conf["lean_lib"][0]["roots"]
    require(len(names) == len(set(names)) == 52, "Lake module list")
    require(set(names) == {p.stem for p in folder.glob("*.lean")}, "Lean file list")
    require((folder / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0", "Lean version")
    require(conf["require"][0]["rev"] == "v4.19.0", "Mathlib version")
    runner = (folder / "verify.sh").read_text(encoding="utf-8")
    order = re.search(r"for f in ([\w ]+); do", runner).group(1).split()
    require(order == names, "Verification order differs from Lake roots")
    outputs = collections.Counter()
    seen = set()
    for name in names:
        src = (folder / (name + ".lean")).read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", src), name)
        for dep in re.findall(r"^import\s+(\S+)", src, re.M):
            require(dep.startswith("Mathlib.") or dep in seen, f"{name} imports {dep}")
        seen.add(name)
        outputs[name] = len(re.findall(r"^#print axioms\s+\S+", src, re.M))
    return outputs


def log_audit(path, expected):
    text = path.read_text(encoding="utf-8")
    require("version 4.19.0" in text and "sorryAx" not in text, "Lean log/version")
    blocks = re.split(r"^Checking (\w+)\s*$", text, flags=re.M)
    require(blocks[1::2] == list(expected), "Module sequence")
    found = set()
    for module, block in zip(blocks[1::2], blocks[2::2]):
        reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", block, re.M)
        require(len(reports) == expected[module], f"Axiom report count in {module}")
        for name, axioms in reports:
            require(set(axioms.split(", ")) == {"propext", "Classical.choice", "Quot.sound"}, name)
            found.add(name)
    require(len(found) == sum(expected.values()) == 184, "Declared axiom reports")
    require({"Optimal.one_switch", "Optimal.scalar", "Energy.minimum", "Rate.value_zero",
             "NullBound.interval", "Rate.cubic"}.issubset(found), "Main declarations")
    print("PASS — 52 source modules, 184 axiom reports in", path.name)


def spring():
    def rows(name):
        with (DATA / name).open(encoding="utf-8", newline="") as stream:
            yield from csv.DictReader(stream)
    first, second = list(rows("counts.csv")), list(rows("counts_two.csv"))
    key = lambda r: (float(r["F"]), float(r["eta"]))
    require(len(first) == len(second) == len(set(map(key, first))) == 96, "Grid summary")
    require(set(map(key, first)) == set(map(key, second)), "Grid keys")
    count = collections.Counter()
    residual = collections.Counter()
    strong = 0
    for r in rows("wins.csv"):
        unit = float(r["ms"]) ** 2 * float(r["F"]) / float(r["m"])
        t = 2 * float(r["eta"]) + 1e-9
        gap = float(r["paper"]) * unit
        best = max(float(r[k]) for k in ("step", "mono", "balance", "frozen", "full"))
        require((1 + float(r["rho"])) * unit <= 10000 + 1e-8, r["id"])
        require(best * unit <= t < gap, r["id"])
        count[key(r)] += 1
        if max(float(r[k]) for k in ("two_um", "two_60", "two_65", "two_70", "two_75")) <= t:
            residual[key(r)] += 1
            strong += int(gap >= 1.2 * t)
    require(all(count[key(r)] == int(r["win"]) for r in first), "Single counts")
    require(all(residual[key(r)] == int(r["win"]) for r in second), "Pair counts")
    totals = [sum(int(r[k]) for r in first) for k in ("eligible", "best", "paper")]
    require(totals == [30371712, 3176242, 3220708], totals)
    require((count.total(), residual.total(), strong) == (44466, 2013, 0), "Headline counts")
    print("PASS — 30,371,712 eligible, 44,466 single-readout wins, 2,013 remaining, 0 strong")



def restore_tables():
    import tarfile
    tables = ['01-robust-oscillators/spring/data/physical.csv', '01-robust-oscillators/spring/data/schedules.csv', '01-robust-oscillators/spring/data/shapes.csv', '01-robust-oscillators/spring/data/stress_values.csv', '01-robust-oscillators/spring/data/two.csv', '01-robust-oscillators/spring/data/wins.csv']
    missing = [n for n in tables if not (ROOT / n).exists()]
    if not missing:
        return
    source = ROOT / 'study-01.tar.xz'
    with source.open('rb') as handle:
        require(hashlib.file_digest(handle, 'sha256').hexdigest() ==
                '9bba92491a748dfd86cd5ec77f92580e31df5ea15da5c970501d32a61860e863', 'snapshot')
    hashes = {name: h for h, name in (r.split('  ', 1) for r in
              (ROOT / 'SHA256SUMS').read_text(encoding='utf-8').splitlines())}
    with tarfile.open(source, 'r|xz') as arc:
        for member in arc:
            name = member.name.removeprefix('./')
            if name not in missing:
                continue
            dest = ROOT / name
            require(dest.resolve().is_relative_to(ROOT) and member.isfile(), name)
            data = arc.extractfile(member).read()
            require(hashlib.sha256(data).hexdigest() == hashes[name], name)
            with dest.open('xb') as out:
                out.write(data)
            print('Restored', name)


def main():
    require(sys.flags.optimize == 0, "Re-run without Python optimization")
    if len(sys.argv) == 3 and sys.argv[1] == "--lean-log":
        log_audit(Path(sys.argv[2]), sources())
        return
    require(len(sys.argv) == 1, "Usage: python3 tools/check.py [--lean-log PATH]")
    restore_tables()
    files = manifest(ROOT)
    manifest(THEORY)
    print(f"PASS — {len(files)} archived files matched SHA-256", flush=True)
    log_audit(THEORY / "results" / "lean.log", sources())
    for script in ("check.py", "audit.py"):
        subprocess.run([sys.executable, str(THEORY / "src" / script)], cwd=THEORY, check=True)
    spring()
    print("Offline checks passed. This command did not compile Lean.")


if __name__ == "__main__":
    main()
