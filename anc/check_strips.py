"""Recompute the hand proof of the paper (Section 3) from the certificate. Python 3, standard library only.

    python check_strips.py pmp24.json

Each row of "pieces" is [x, y, width, height] from the lower left corner of the square. The script
shares no code with verify.py or check_grid.py. It does the following, and fails with a message
(also under python -O) as soon as one step is false:

  1. the reduction: the horizontal numbers x, w have a greatest common divisor a, the vertical
     numbers y, h have a greatest common divisor b, and gcd(a, b) = 1;
  2. in the reduced coordinates the rectangles have a common area and fill a rectangle of
     size (n/a) x (n/b) strip by strip: between two consecutive vertical cut lines the rectangles
     containing the strip are stacked from the bottom edge to the top edge with no gap or overlap;
  3. the 2k side lengths of the square are pairwise distinct, and this is also derived from the
     reduced numbers as in the paper: the widths are distinct, and a width a*w' equals a height
     b*h' only if w' = b*t and h' = a*t for a common t, which does not happen.
"""

import json
import sys
from math import gcd
from functools import reduce


def need(condition, message):
    if not condition:
        raise SystemExit("FAILED: " + message)


def main(path):
    with open(path, encoding="utf-8") as handle:
        data = json.load(handle)
    n, height = data["W"], data["H"]
    pieces = [tuple(p) for p in data["pieces"]]
    k = len(pieces)
    need(type(n) is int and type(height) is int and n == height > 0, "expected a square of positive integer side")
    need(k >= 2, "need at least two rectangles")
    need(all(type(v) is int for p in pieces for v in p), "non-integer entry")
    need(all(x >= 0 and y >= 0 and w > 0 and h > 0 for x, y, w, h in pieces), "negative position or empty rectangle")

    # 1. reduction
    a = reduce(gcd, [v for x, _, w, _ in pieces for v in (x, w)] + [n])
    b = reduce(gcd, [v for _, y, _, h in pieces for v in (y, h)] + [n])
    need(gcd(a, b) == 1, f"gcd({a}, {b}) is not 1")
    big_w, big_h = n // a, n // b
    red = [(x // a, y // b, w // a, h // b) for x, y, w, h in pieces]

    # 2. strips
    areas = {w * h for _, _, w, h in red}
    need(len(areas) == 1, "reduced areas differ")
    area = areas.pop()
    need(area * k == big_w * big_h, "total reduced area differs from that of the big rectangle")
    cuts = sorted({0, big_w} | {v for x, _, w, _ in red for v in (x, x + w)})
    need(cuts[0] == 0 and cuts[-1] == big_w, "a rectangle sticks out horizontally")
    appearances = [0] * k
    for left, right in zip(cuts, cuts[1:]):
        column = sorted((y, y + h, i) for i, (x, y, w, h) in enumerate(red) if x <= left and right <= x + w)
        top = 0
        for lower, upper, i in column:
            need(lower == top, f"gap or overlap above height {top} in the strip [{left}, {right}]")
            top = upper
            appearances[i] += 1
        need(top == big_h, f"the strip [{left}, {right}] is filled up to {top}, not {big_h}")
    for i, (x, y, w, h) in enumerate(red):
        inside = sum(1 for left, right in zip(cuts, cuts[1:]) if x <= left and right <= x + w)
        need(appearances[i] == inside, f"rectangle {i + 1} is not stacked in all the strips it spans")

    # 3. distinct lengths
    widths = [w for _, _, w, _ in red]
    heights = [h for _, _, _, h in red]
    need(len(set(widths)) == k and len(set(heights)) == k, "two widths or two heights coincide")
    wide = {i + 1: w // b for i, w in enumerate(widths) if w % b == 0}
    tall = {j + 1: h // a for j, h in enumerate(heights) if h % a == 0}
    need(not (set(wide.values()) & set(tall.values())), "a width equals a height")
    need(all(a * w != b * h for w in widths for h in heights), "a width equals a height")
    lengths = {v for _, _, w, h in pieces for v in (w, h)}
    need(len(lengths) == 2 * k, "the 2k side lengths of the square are not distinct")

    print(f"OK  n={n}  k={k}  reduction {a} x {b}  big rectangle {big_w}x{big_h}  "
          f"reduced area={area}  strips={len(cuts) - 1}  distinct side lengths={len(lengths)}")
    print(f"    widths divisible by {b}: {wide}   heights divisible by {a}: {tall}")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python check_strips.py pmp24.json")
    main(sys.argv[1])
