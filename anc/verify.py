"""Verify the square certificates by integer arithmetic alone (Python 3).

Run without arguments to check every pmp*.json next to this file, or pass JSON paths.
Rows are [x, y, width, height] from the lower left. No search code is imported.
"""

import json
import sys
from itertools import combinations
from pathlib import Path


def verify(data):
    n, tiles = data["W"], data["pieces"]
    if type(n) is not int or type(data["H"]) is not int or not (n == data["H"] > 0):
        raise ValueError("expected a square of positive integer side")
    k = len(tiles)
    if k < 2:
        raise ValueError("need at least two tiles")
    shapes = set()
    for i, (x, y, w, h) in enumerate(tiles, 1):
        if not all(type(v) is int for v in (x, y, w, h)):
            raise ValueError(f"tile {i} has a noninteger entry")
        if not (0 <= x < x + w <= n and 0 <= y < y + h <= n):
            raise ValueError(f"tile {i} is degenerate or outside the square")
        if k * w * h != n * n:
            raise ValueError(f"tile {i} has the wrong area")
        shape = min(w, h), max(w, h)
        if shape in shapes:
            raise ValueError(f"tile {i} repeats a shape up to rotation")
        shapes.add(shape)

    for (i, (x, y, w, h)), (j, (u, v, a, b)) in combinations(enumerate(tiles, 1), 2):
        if not (x + w <= u or u + a <= x or y + h <= v or v + b <= y):
            raise ValueError(f"tiles {i} and {j} overlap")

    # Coverage already follows by equal cardinality. Independently partition
    # each vertical slab into consecutive half-open intervals, with no gaps.
    cuts = sorted({0, n} | {v for x, _, w, _ in tiles for v in (x, x + w)})
    for left, right in zip(cuts, cuts[1:]):
        intervals = sorted((y, y + h) for x, y, w, h in tiles if x <= left and right <= x + w)
        top = 0
        for lo, hi in intervals:
            if lo != top:
                raise ValueError(f"gap or overlap in slab [{left}, {right})")
            top = hi
        if top != n:
            raise ValueError(f"uncovered top in slab [{left}, {right})")
    return n, k, n * n // k


if __name__ == "__main__":
    paths = [Path(arg) for arg in sys.argv[1:]] or sorted(Path(__file__).parent.glob("pmp*.json"))
    if not paths:
        raise SystemExit("no certificates found")
    for path in paths:
        data = json.loads(path.read_bytes())
        n, k, area = verify(data)
        lengths = {side for _, _, w, h in data["pieces"] for side in (w, h)}
        print(f"{path.name} OK   n={n}   k={k}   area={area}   distinct side lengths={len(lengths)}")
