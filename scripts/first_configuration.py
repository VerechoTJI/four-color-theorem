"""Independently count extensions in the diagram of cf001.

The ring and interior are processed separately from the general proof of
C-reducibility. This test is about direct extension, with the ring unchanged.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import permutations
import json
from pathlib import Path

from examples import drawing, enumerate_all, require


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    data = json.loads(parser.parse_args().file.read_text(encoding="utf-8"))
    require((data["ring"], data["interior"]) == (6, 4), "wrong ring or interior")
    graph = drawing(data["drawing"], 10, 21)
    rim = [adj & set(range(6)) for adj in graph[:6]]
    require(all(rim[i] == {(i + 1) % 6, (i - 1) % 6} for i in range(6)), "expected a 6-cycle")
    require(all(len(adj) == 5 for adj in graph[6:]), "wrong interior")
    print("cf001: coordinates and 21 edges checked, 6 outer and 4 interior vertices.")
    boundaries = enumerate_all(rim)
    whole = enumerate_all(graph)
    fibers = Counter(c[:6] for c in whole)
    counts = Counter(fibers[b] for b in boundaries)
    require(len(boundaries) == data["totalBoundaries"] == 732, "boundary count")
    require(len(whole) == data["totalColorings"] == 576, "whole count")
    require(counts == {0: 348, 1: 192, 2: 192} and
            [counts[k] for k in range(3)] == data["counts"], "extension counts")
    print("732 valid boundaries. Extensions per boundary: 0 for 348, 1 for 192, 2 for 192.")
    no, yes, filled = (tuple(data[k]) for k in ("alternating", "changed", "filled"))
    require(no == (0, 1, 0, 1, 0, 1) and no in boundaries and fibers[no] == 0, "alternating")
    require(yes == (0, 1, 0, 1, 0, 2) and filled in whole and
            filled[:6] == yes and fibers[yes] == 1, "changed")
    print("The alternating boundary has no direct extension. The changed one has exactly one.")
    normalized = set(map(tuple, data["normalized"]))
    require(normalized == {c for c in whole if (c[0], c[1], c[6]) == (0, 1, 2)}
            and len(normalized) == 24, "normalization")
    require({tuple(p[i] for i in c) for c in normalized for p in permutations(range(4))} == whole,
            "color permutations")
    print("576 colorings, recovered independently from the 24 normalized colorings.")


if __name__ == "__main__":
    main()
