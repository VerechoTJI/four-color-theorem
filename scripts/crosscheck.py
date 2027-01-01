"""Export a fixed set of Lean theorems and check the same bytes with two kernels.

The tools are optional, separate from the normal project build.
See SOURCES.md for the versions and the origin of the primitive target list.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import time

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PRIMITIVES = """Quot Quot.mk Quot.lift Quot.ind propext Quot.sound Classical.choice
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor
Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
String.mk Char optParam autoParam semiOutParam outParam""".split()
GROUPS = {
    "counts": ("Counts", ["Icosahedron.coloring_count"]),
    "links": ("Identities CliqueSum Exclusion Readout", [
        "ATG.amalgamate", "ATG.boundary_res", "graph_partition_count",
        "Enumeration.succeeds", "FinitePoints.relations_eq_ker",
        "ColorAlgebra.equations_iff", "ColorAlgebra.dimension_four",
        "width_eq_dimension", "Icosahedron.dimension", "SplitClique.count",
        "Separation.clique_sum", "Separation.read_width", "extend_clique",
        "triangle_lower_bound", "read_score", "four_positive_of_width",
        "last_arity", "impossible_at_twelve"]),
    "framework": ("Induction", ["finite_graph_of_checks", "map_of_checks", "compactness_of_drawings"]),
    "main": ("Theorem", ["four_color_theorem", "four_color_any", "four_color_map",
                         "four_color_hypermap", "positive_partition"]),
}


def inspect(path, targets):
    """Require the named theorems, check the axiom list and identify the file."""
    found, axioms = set(), set()
    names = {0: ""}
    digest = hashlib.sha256()
    with path.open("rb") as data:
        for line in data:
            digest.update(line)
            if not any(key in line for key in (b'"str":', b'"num":', b'"axiom":', b'"thm":')):
                continue
            obj = json.loads(line)
            if "in" in obj and ("str" in obj or "num" in obj):
                part = "str" if "str" in obj else "num"
                node = obj[part]
                prefix = names[node["pre"]]
                names[obj["in"]] = (prefix + "." if prefix else "") + str(node["str" if part == "str" else "i"])
            if "thm" in obj:
                name = names[obj["thm"]["name"]]
                if name in targets:
                    found.add(name)
            if "axiom" in obj:
                axioms.add(names[obj["axiom"]["name"]])
    if set(targets) != found:
        raise ValueError(f"missing exported theorems: {set(targets) - found}")
    if axioms != AXIOMS:
        raise ValueError(f"unexpected axiom list: {sorted(axioms)}")
    print("Theorems:", ", ".join(sorted(found)))
    print("Axioms (including requested primitives):", ", ".join(sorted(axioms)))
    print("Export bytes:", path.stat().st_size)
    print("Export SHA-256:", digest.hexdigest(), flush=True)
    return digest.hexdigest()


def run(command, log, out=None):
    print("Running", " ".join(map(str, command)), flush=True)
    start = time.monotonic()
    with log.open("wb") as errors:
        result = subprocess.run(command, stdout=out or errors, stderr=errors, check=False)
    print(f"{command[0]} returned {result.returncode} after {time.monotonic() - start:.1f}s", flush=True)
    if result.returncode:
        with log.open("rb") as data:
            data.seek(max(0, log.stat().st_size - 2500))
            print(data.read().decode(errors="replace"), file=sys.stderr)
        result.check_returncode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", choices=GROUPS, default="main", nargs="?")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--reuse-export", metavar="SHA256",
                        help="require an existing export with this exact digest")
    parser.add_argument("--only", choices=("nanoda", "con-ron"),
                        help="run a single external checker and report just its verdict")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    required = [] if args.reuse_export else ["lake", "lean4export"]
    if args.only != "nanoda":
        required.append("con-ron")
    if args.only != "con-ron":
        required.append("nanoda_bin")
    for tool in required:
        if shutil.which(tool) is None:
            parser.error(f"missing {tool} on PATH")
    module, roots = GROUPS[args.group]
    directory = args.output or (Path(".lake") / "crosscheck" / args.group)
    directory.mkdir(exist_ok=True, parents=True)
    path = directory / "export.ndjson"
    targets = ["FourColorTheorem." + name for name in roots]
    modules = ["FourColorTheorem." + name for name in module.split()]
    if args.reuse_export:
        digest = inspect(path, targets)
        if digest != args.reuse_export:
            raise ValueError("the requested SHA-256 does not match the existing export")
    else:
        part = path.with_suffix(".part")
        with part.open("wb") as data:
            run(["lake", "env", "lean4export", *modules, "--",
                 *PRIMITIVES, *targets], directory / "export.log", data)
        digest = inspect(part, targets)
        part.replace(path)
    if args.only != "con-ron":
        config = directory / "nanoda.json"
        config.write_text(json.dumps({
            "use_stdin": False,
            "export_file_path": str(path.resolve()),
            "permitted_axioms": sorted(AXIOMS),
            "unpermitted_axiom_hard_error": True,
            "num_threads": args.jobs,
            "nat_extension": True,
            "string_extension": True,
        }, indent=2) + "\n")
        run(["nanoda_bin", config], directory / "nanoda.log")
    if args.only != "nanoda":
        run(["con-ron", "--verified", f"--jobs={args.jobs}", path], directory / "con-ron.log")
    with path.open("rb") as data:
        if hashlib.file_digest(data, "sha256").hexdigest() != digest:
            raise ValueError("export changed during the check")
    if args.only:
        print(f"External check passed: {args.only}.")
    else:
        print("Both external checks passed.")


if __name__ == "__main__":
    main()
