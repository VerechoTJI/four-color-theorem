"""Cross-check the small integer drawings and colorings printed by CheckPaint.lean.

Run from the project root with python3 scripts/examples.py verification/examples.json.
Only the standard library is needed. This finite test does not check the general theorem.
"""
import argparse
from itertools import combinations, permutations
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def drawing(data, n, m):
    """Return the adjacency sets after checking distinct vertices and simple straight edges."""
    points = [tuple(p) for p in data["positions"]]
    edges = [tuple(e) for e in data["edges"]]
    require(len(points) == len(set(points)) == n, "bad vertex set")
    require(all(len(p) == 2 and all(type(x) is int for x in p) for p in points), "bad coordinates")
    require(len(edges) == len(set(edges)) == m, "bad edge set")
    require(all(0 <= a < b < n for a, b in edges), "bad endpoint order")

    def side(a, b, c):
        x, y = points[a]
        u, v = points[b]
        w, z = points[c]
        return (u - x) * (z - y) - (v - y) * (w - x)

    adj = [set() for _ in points]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
        require(all(side(a, b, x) for x in range(n) if x not in (a, b)), "collinear edge and vertex")
    for (a, b), (c, d) in combinations(edges, 2):
        if {a, b}.isdisjoint({c, d}):
            require(side(a, b, c) * side(a, b, d) > 0 or side(c, d, a) * side(c, d, b) > 0,
                    f"crossing between {(a, b)} and {(c, d)}")
    return adj


def enumerate_all(adj, palette=4):
    """Exhaustive search with no fixed colors, choosing the highest degree first."""
    order = sorted(range(len(adj)), key=lambda x: (-len(adj[x]), x))
    color = [-1] * len(adj)

    def visit(i):
        if i == len(order):
            yield tuple(color)
            return
        x = order[i]
        available = set(range(palette)) - {color[y] for y in adj[x]}
        for c in available:
            color[x] = c
            yield from visit(i + 1)
        color[x] = -1

    return set(visit(0))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    args = parser.parse_args()
    data = json.loads(args.file.read_text(encoding="utf-8"))
    diamond = data["diamond"]
    shared = drawing(diamond["drawing"], 4, 5)
    pairs = enumerate_all(shared)
    require(len(pairs) == len(diamond["colorings"]) == 48 and
            set(map(tuple, diamond["colorings"])) == pairs, "wrong shared-edge colorings")
    for a, b in permutations(range(4), 2):
        require(sum(c[1:3] == (a, b) for c in pairs) == 4, "wrong fixed-edge count")
    print("Two triangles: drawing checked, 48 colorings and 4 per fixed shared edge.")
    tetra = drawing(data["tetrahedron"]["drawing"], 4, 6)
    require(not enumerate_all(tetra, 3), "three colors on K4")
    complete = data["tetrahedron"]["colorings"]
    require(len(set(map(tuple, complete))) == len(complete) == 24 and
            set(map(tuple, complete)) == enumerate_all(tetra), "K4 count")
    print("K4: drawing checked, 0 three-colorings and 24 four-colorings.")

    example = data["deletion"]
    graph = drawing(example["drawing"], 6, 12)
    solutions = enumerate_all(graph)
    before = example["before"]
    require(len(before) == 5 and all(c in range(4) for c in before), "invalid partial colors")
    require(all(before[x] != before[y] for x in range(5) for y in graph[x] if y < 5),
            "conflict before adding the last vertex")
    require({before[v] for v in graph[5]} == set(range(4)), "last vertex has an available color")
    require(tuple(example["after"]) in solutions, "invalid alternative")
    print("Six vertices: drawing checked, all four colors blocked at vertex 5, alternative verified.")

    ico = data["icosahedron"]
    graph = drawing(ico["drawing"], 12, 30)
    require(all(len(nbrs) == 5 for nbrs in graph), "icosahedron degrees")
    require(all(j in graph[i] for i, j in combinations(range(3), 2)), "outer triangle missing")
    solutions = enumerate_all(graph)
    base = {tuple(c) for c in ico["normalized"]}
    require(len(base) == len(ico["normalized"]) == 10, "duplicate or missing representatives")
    require(base == {c for c in solutions if c[:3] == (0, 1, 2)}, "wrong normalized list")
    orbit = {tuple(p[x] for x in c) for p in permutations(range(4)) for c in base}
    require(len(orbit) == 240 and orbit == solutions, "wrong orbit or total count")
    require(tuple(ico["automatic"]) in solutions, "bad automatic coloring")
    require(ico["fixed"][:3] == [2, 3, 1] and tuple(ico["fixed"]) in solutions, "bad precoloring")
    print("Icosahedron: drawing checked, both searches verified, 10 representatives.")
    print("All 240 distinct permutations of representative colorings agree with exhaustive search.")


if __name__ == "__main__":
    main()
