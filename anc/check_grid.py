"""Second, independent check of a square certificate (Python 3, standard library only).

    python check_grid.py pmp24.json

Each row of "pieces" is [x, y, width, height] from the lower left corner. The script cuts the
square along every x and y coordinate that occurs as a side of a rectangle, and checks that
each cell of this coarse grid lies in exactly one rectangle. It also checks integrality,
equal areas and that no two rectangles are congruent, rotations included. It shares no code
with verify.py. Every test raises an error, so a wrong certificate is also refused by python -O.
"""

import json
import sys


def need(condition, message):
    if not condition:
        raise SystemExit("FAILED: " + message)


def main(path):
    with open(path, encoding="utf-8") as handle:
        data = json.load(handle)
    n, pieces = data["W"], [tuple(p) for p in data["pieces"]]
    k = len(pieces)
    need(type(n) is int and n == data["H"], "not a square of integer side")
    need(k >= 2, "need at least two rectangles")
    need(all(type(v) is int and v >= 0 for p in pieces for v in p), "non-integer entry")
    need(all(w > 0 and h > 0 and x + w <= n and y + h <= n for x, y, w, h in pieces), "a rectangle is empty or outside the square")
    areas = {w * h for _, _, w, h in pieces}
    need(len(areas) == 1, "areas differ")
    area = areas.pop()
    need(area * k == n * n, "total area differs from n^2")
    shapes = {tuple(sorted((w, h))) for _, _, w, h in pieces}
    need(len(shapes) == k, "two rectangles are congruent")

    xs = sorted({0, n} | {v for x, _, w, _ in pieces for v in (x, x + w)})
    ys = sorted({0, n} | {v for _, y, _, h in pieces for v in (y, y + h)})
    ix = {v: i for i, v in enumerate(xs)}
    iy = {v: i for i, v in enumerate(ys)}
    count = [[0] * (len(ys) - 1) for _ in range(len(xs) - 1)]
    for x, y, w, h in pieces:
        for i in range(ix[x], ix[x + w]):
            for j in range(iy[y], iy[y + h]):
                count[i][j] += 1
    bad = sum(c != 1 for column in count for c in column)
    need(bad == 0, f"{bad} grid cells are covered 0 or at least 2 times")
    lengths = {v for _, _, w, h in pieces for v in (w, h)}
    print(f"OK  n={n}  k={k}  area={area}  grid={len(xs) - 1}x{len(ys) - 1}  "
          f"distinct side lengths={len(lengths)}")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python check_grid.py pmp24.json")
    main(sys.argv[1])
