"""Check pinned source files, module inventory and local proof data.

Usage (from the project root):
    python3 scripts/sources.py
    python3 scripts/sources.py --study /path/to/FourColorStudy --math /path/to/math
The two optional checkouts must be at the revisions recorded in SOURCES.md.
All Git operations read local objects. No network connection is needed.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess

STUDY_REV = "aef0979891997ebd3be6a6b8de81eba5ae83a4e5"
MATH_REV = "0364b3e06d1c3b91010358658966a9ae79491f15"
MATHLIB_REV = "d13f23b723b8a846827a245b89c10fc7d3f11612"
CHANGED = {"FourColor/Patch.lean", "FourColor/Fast/Part.lean",
           "FourColor/Fast/Hubcap.lean", "FourColor/Fast/RedPart.lean"}
STUDY = Path("vendor/fourcolor-study")
OAI = Path("vendor/openai-math")
UPSTREAM = STUDY / "upstream"


def check(test, message):
    if not test:
        raise ValueError(message)


def original_blobs(repo, revision):
    head = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
    check(head == revision, f"wrong revision of {repo}: {head}")
    tree = subprocess.check_output(["git", "-C", repo, "ls-tree", "-r", "-z", "HEAD"])
    blobs = {}
    for item in tree.split(b"\0"):
        if not item:
            continue
        info, name = item.split(b"\t", 1)
        mode, kind, oid = info.split()
        if kind == b"blob":
            blobs[name.decode()] = oid.decode()
    return blobs


def compare(root, files, origin, original, modifications=frozenset()):
    # Git computes object IDs on the bytes as stored, without working tree filters.
    hashes = subprocess.check_output(
        ["git", "hash-object", "--no-filters", *files], text=True
    ).splitlines()
    check(len(hashes) == len(files), "unexpected number of Git object IDs")
    changed = set()
    for file, blob in zip(files, hashes):
        name = file.relative_to(root).as_posix()
        src = origin + name
        if name == "FourColor/ChargeBound.lean":
            src = origin + "FourColor/Unavoidability.lean"
        check(src in original, f"upstream file missing: {src}")
        if blob != original[src]:
            changed.add(name)
    check(changed == modifications, "unexpected differing files: " + str(changed ^ modifications))
    print(f"{root}: {len(files)-len(changed)} exact copies, {len(changed)} local adaptations")
    for name in sorted(changed):
        print(f"  {name}")


def check_cases():
    root = UPSTREAM / "FourColor"
    batch = (root / "Reducibility.lean").read_text()
    files = sorted((root / "Reducibility").glob("Cf*.lean"))
    check(len(files) == 633, "expected 633 configuration files")
    sizes = Counter()
    for i, path in enumerate(files, 1):
        suffix = f"{i:03d}"
        check(path.stem == "Cf" + suffix, str(path))
        text = path.read_text()
        check(re.findall(r"^#engine_certify (cf\d+)$", text, re.M) == ["cf" + suffix], str(path))
        net = re.findall(r"^import FourColor\.Reducibility\.Nets(\d+)$", text, re.M)
        check(len(net) == 1 and 6 <= int(net[0]) <= 14, f"bad ring size in {path}")
        check(f"import FourColor.Reducibility.Cf{suffix}\n" in batch, f"missing import {suffix}")
        check(f"cf{suffix}_reducible" in batch, f"missing certificate {suffix}")
        sizes[int(net[0])] += 1
    print("Configurations in source:", len(files))
    print("Ring sizes:", ", ".join(f"{k} -> {v}" for k, v in sorted(sizes.items())))
    local = Path("FourColorTheorem/Certificates.lean").read_text()
    for i in range(5, 12):
        check(f"import FourColor.Present.P{i}.Exclude\n" in local, f"missing exclusion import {i}")
        check(f"theorem exclude{i} : ExcludedArity {i}" in
              (root / f"Present/P{i}/Exclude.lean").read_text(), f"wrong exclusion {i}")
    print("Arity exclusions in source: 5 through 11")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--study", type=Path)
    parser.add_argument("--math", type=Path)
    args = parser.parse_args()
    check(Path("lean-toolchain").read_text().strip() == "leanprover/lean4:v4.34.1", "toolchain")
    manifest = json.loads(Path("lake-manifest.json").read_text())
    mathlib = next(row for row in manifest["packages"] if row["name"] == "mathlib")
    check(mathlib["rev"] == MATHLIB_REV, "mathlib revision")
    print("Lean 4.34.1, Mathlib", MATHLIB_REV)
    for repo, expected in ((OAI, 42), (STUDY / "FourColorStudy", 5), (UPSTREAM, 803)):
        n = len(list(repo.rglob("*.lean")))
        check(n == expected, f"{repo}: got {n}, expected {expected}")
        print(f"{repo}: {n} Lean sources")
    for name in ("Unavoidability", "Combinatorial4ct", "FourColorThm", "Solution"):
        check(not (UPSTREAM / "FourColor" / f"{name}.lean").exists(), f"unexpected {name}")
    check_cases()
    if args.math:
        blobs = original_blobs(args.math, MATH_REV)
        compare(OAI, sorted(OAI.rglob("*.lean")), "lean/", blobs)
        compare(OAI, [OAI / "LICENSE"], "", blobs)
    if args.study:
        blobs = original_blobs(args.study, STUDY_REV)
        compare(STUDY, sorted((STUDY / "FourColorStudy").rglob("*.lean")) +
                [STUDY / "LICENSE", STUDY / "NOTICE"], "", blobs)
        compare(UPSTREAM, sorted(p for p in UPSTREAM.rglob("*") if p.is_file()),
                "upstream/fourcolor/", blobs, CHANGED | {"FourColor/ChargeBound.lean"})
    print("Source inventory passed. Verify.lean checks the compiled proof dependencies separately.")


if __name__ == "__main__":
    main()
