"""Recreate the 633-row CSV from Lake traces after building the Lean project.

Usage: python3 scripts/configurations.py --check verification/configurations.csv
Omit --check to write CSV to stdout. No partial report is emitted on failure.
These are the engine's counters. Verify.lean checks the actual proof terms.
"""
import argparse
from collections import Counter
import csv
import io
import json
from pathlib import Path
import re
import sys

SOURCE = Path("vendor/fourcolor-study/upstream/FourColor/Reducibility")
BUILT = Path(".lake/build/lib/lean/FourColor/Reducibility")
COLUMNS = ("configuration", "ring", "rounds", "checkpoint_steps",
           "rounds_per_step", "checkpoints", "checkpoint_bytes")
COUNTERS = re.compile(
    r"FourColor\.(cf\d{3}): ring (\d+), (\d+) rounds, (\d+) checkpoint steps of "
    r"≤ (\d+) rounds, (\d+) checkpoints \((\d+) bytes\)$"
)


def record(number, source=SOURCE, built=BUILT):
    module = f"Cf{number:03d}"
    name = module.lower()
    imports = re.findall(r"^import FourColor\.Reducibility\.Nets(\d+)$",
                         (source / f"{module}.lean").read_text(encoding="utf-8"), re.M)
    path = built / f"{module}.trace"
    trace = json.loads(path.read_text(encoding="utf-8"))
    artifact = path.with_suffix(".olean")
    digest = path.with_suffix(".olean.hash").read_text().strip()
    if trace["synthetic"] or not artifact.stat().st_size or (
            digest + ".olean" not in trace["outputs"]["o"]):
        raise ValueError(f"{path}: missing compiled output or inconsistent Lake metadata")
    rows = [m.groups() for entry in trace["log"] if entry["level"] == "info"
            and (m := COUNTERS.search(entry["message"]))]
    if len(rows) != 1 or rows[0][0] != name or imports != [rows[0][1]]:
        raise ValueError(f"{path}: missing, mismatched or duplicate engine record")
    ring, rounds, steps, limit, points, size = map(int, rows[0][1:])
    if not 6 <= ring <= 14 or not limit or steps != (rounds + limit - 1) // limit or points != steps + 1:
        raise ValueError(f"{path}: inconsistent checkpoint counts")
    return name, ring, rounds, steps, limit, points, size


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path, metavar="CSV")
    args = parser.parse_args()
    rows = [record(i) for i in range(1, 634)]
    data = io.StringIO(newline="")
    writer = csv.writer(data, lineterminator="\n")
    writer.writerow(COLUMNS)
    writer.writerows(rows)
    if args.check:
        if data.getvalue() != args.check.read_text(encoding="utf-8"):
            raise ValueError(f"counters differ from {args.check}")
        print("All 633 rows match the Engine counters recorded by Lake.")
        print("Ring sizes:", dict(sorted(Counter(row[1] for row in rows).items())))
        print("Total rounds:", sum(row[2] for row in rows))
        print("Total checkpoints:", sum(row[5] for row in rows))
    else:
        sys.stdout.write(data.getvalue())


if __name__ == "__main__":
    main()
