"""Fresh verification of the 24-rectangle table as printed in the PDF. No project code is used."""
import json
import math
import sys
from collections import Counter
from itertools import combinations

raw = json.load(open(sys.argv[1]))  # the list written by frompdf.py, or pmp24.json
T = [tuple(r) for r in (raw["pieces"] if isinstance(raw, dict) else raw)]
N, K = 4435200, 24
A = N * N // K


def factor(v):
    out, p = {}, 2
    while p * p <= v:
        while v % p == 0:
            out[p] = out.get(p, 0) + 1
            v //= p
        p += 1
    if v > 1:
        out[v] = out.get(v, 0) + 1
    return out


def show(v):
    return ".".join(f"{p}^{e}" if e > 1 else str(p) for p, e in factor(v).items())


print("== numbers of the statement")
print("n =", N, "=", show(N), "| n^2 divisible by 24:", N * N % K == 0)
print("A =", A, "=", show(A), "| A printed in the paper:", A == 819624960000)
print("24 is a square:", math.isqrt(24) ** 2 == 24, "| A is a square:", math.isqrt(A) ** 2 == A)

print("== (a) bounds, lower ones included")
print("x,y >= 0:", all(x >= 0 and y >= 0 for x, y, _, _ in T),
      "| w,h > 0:", all(w > 0 and h > 0 for _, _, w, h in T),
      "| x+w, y+h <= n:", all(x + w <= N and y + h <= N for x, y, w, h in T))

print("== (b) areas:", {w * h for _, _, w, h in T} == {A})

print("== (c) pairs")
modes = Counter()
for (i, r), (j, s) in combinations(enumerate(T, 1), 2):
    horiz = r[0] + r[2] <= s[0] or s[0] + s[2] <= r[0]
    vert = r[1] + r[3] <= s[1] or s[1] + s[3] <= r[1]
    modes[(horiz, vert)] += 1
print(dict(modes), "total", sum(modes.values()), "| overlapping pairs:", modes[(False, False)])

print("== (d) distinct lengths:", len({v for _, _, w, h in T for v in (w, h)}))
print("pairs congruent up to rotation:",
      sum(sorted(r[2:]) == sorted(s[2:]) for r, s in combinations(T, 2)),
      "| squares among the rectangles:", sum(w == h for _, _, w, h in T))

print("== coverage, method 1: signed corners (sum of indicator functions = indicator of the square)")
c = Counter()
for x, y, w, h in T:
    c[(x, y)] += 1
    c[(x + w, y)] -= 1
    c[(x, y + h)] -= 1
    c[(x + w, y + h)] += 1
left = {k: v for k, v in c.items() if v}
print("remaining corners:", left, "| expected:",
      left == {(0, 0): 1, (N, 0): -1, (0, N): -1, (N, N): 1})

xs = sorted({v for x, _, w, _ in T for v in (x, x + w)})
ys = sorted({v for _, y, _, h in T for v in (y, y + h)})
print("== coverage, method 2: every column and every row is an exact stack")
print("columns:", len(xs) - 1, "rows:", len(ys) - 1)
for cuts, lo, ln, base, size, name in ((xs, 0, 2, 1, 3, "column"), (ys, 1, 3, 0, 2, "row")):
    ok = True
    for a, b in zip(cuts, cuts[1:]):
        stack = sorted((r[base], r[base] + r[size], i) for i, r in enumerate(T, 1)
                       if r[lo] <= a and b <= r[lo] + r[ln])
        ok &= stack[0][0] == 0 and stack[-1][1] == N
        ok &= all(p[1] == q[0] for p, q in zip(stack, stack[1:]))
        print(f"  {name} [{a}, {b}):", " ".join(str(s[2]) for s in stack))
    print(f"  all {name}s are exact stacks: {ok}")

print("== vertices: no point where four rectangles meet, T-junctions only")
pts = Counter((x + dx * w, y + dy * h) for x, y, w, h in T for dx in (0, 1) for dy in (0, 1))
print(Counter(pts.values()))

print("== scale")
gx = math.gcd(N, *(v for x, _, w, _ in T for v in (x, w)))
gy = math.gcd(N, *(v for _, y, _, h in T for v in (y, h)))
g = math.gcd(gx, gy)
print("gcd of all coordinates:", g, "| gcd of x data:", gx, "| gcd of y data:", gy)
W, H = N // gx, N // gy
print(f"primitive rectangle {W} x {H}; smallest square of the same type: {math.lcm(W, H)}")
print("area of each piece in the primitive rectangle:", {(w // gx) * (h // gy) for _, _, w, h in T})
for i, (x, y, w, h) in enumerate(T, 1):
    print(f"  {i:2d}  x'={x // gx:6d} y'={y // gy:5d} w'={w // gx:6d} h'={h // gy:5d}"
          f"   w={show(w):28s} h={show(h)}")
