"""Read the tables back from the printed PDFs and compare every copy of the data.

Usage: python frompdf.py <directory of the two PDFs> <output json>. Needs PyMuPDF.
No project script is imported. The reduced table (Table 1, in two blocks of twelve rows) is
scaled by 275 and 672 and compared with pmp24.json; the table of the 48 lengths (Table 2) must be
strictly increasing and equal to the widths and heights. Sources compared: PDF (EN), PDF (FR),
pmp24.json, the Lean file and the TikZ figure.
"""
import json
import re
import sys
from pathlib import Path

import pymupdf

REPO = Path(__file__).resolve().parents[1]
BUILD = Path(sys.argv[1])
N = 4435200


def words_by_line(page):
    """Group the words of a page by baseline, left to right."""
    rows = {}
    for x0, y0, x1, y1, w, *_ in page.get_text("words"):
        rows.setdefault(round((y0 + y1) / 2), []).append((x0, x1, w))
    merged = []
    for key in sorted(rows):
        if merged and key - merged[-1][0] <= 2:
            merged[-1][1].extend(rows[key])
        else:
            merged.append([key, list(rows[key])])
    return [(k, sorted(v)) for k, v in merged]


def numbers(line):
    """Join digit groups separated by a thin space; a wide gap starts a new number."""
    out, last = [], None
    for x0, x1, w in line:
        if not re.fullmatch(r"\d+", w):
            return None
        if last is not None and x0 - last < 3.0 and len(w) == 3:
            out[-1] += w
        else:
            out.append(w)
        last = x1
    return [int(v) for v in out]


def tables(pdf):
    """Return the reduced rows (24 of them), and the 48 lengths, as printed."""
    doc = pymupdf.open(pdf)
    left, right, lengths = [], [], []
    for page in doc:
        for _, line in words_by_line(page):
            nums = numbers(line)
            if nums is None:
                continue
            if len(nums) == 10 and nums[0] == len(left) + 1 and nums[5] == len(right) + 13:
                left.append(tuple(nums[1:5]))
                right.append(tuple(nums[6:10]))
            elif len(nums) == 8:
                lengths.extend(nums)
    return left + right, lengths


data = json.loads((REPO / "anc/pmp24.json").read_text(encoding="utf-8"))
ref = [tuple(p) for p in data["pieces"]]
assert data["W"] == data["H"] == N
print("json rows:", len(ref))

for name in ("pmp24", "pmp24-fr"):
    reduced, lengths = tables(BUILD / f"{name}.pdf")
    scaled = [(275 * x, 672 * y, 275 * w, 672 * h) for x, y, w, h in reduced]
    print(f"{name}.pdf: table 1 rows={len(reduced)} (x275, x672) equal to json: {scaled == ref};"
          f" table 2 entries={len(lengths)} strictly increasing: {all(a < b for a, b in zip(lengths, lengths[1:]))}"
          f" same set as w,h of the json: {sorted(v for _, _, w, h in ref for v in (w, h)) == lengths}")

lean = (REPO / "anc/PerfectMondrian24.lean").read_text(encoding="utf-8")
rows = [tuple(map(int, m)) for m in re.findall(r"⟨(\d+), (\d+), (\d+), (\d+)⟩", lean)]
print("lean rows:", len(rows), "equal to json:", rows == ref)

fig = (REPO / "figure24.tex").read_text(encoding="utf-8")
rects = re.findall(r"\\draw\[thin\] \(([\d.]+),([\d.]+)\) rectangle \(([\d.]+),([\d.]+)\);"
                   r" \\node\[.*?\] at \(([\d.]+),([\d.]+)\) \{(\d+)\}", fig)
worst = 0
for (a, b, c, d, u, v, label), (x, y, w, h) in zip(rects, ref):
    vals = [x, y, x + w, y + h]
    worst = max(worst, *(abs(float(s) - 11 * t / N) for s, t in zip((a, b, c, d), vals)))
    assert float(a) < float(u) < float(c) and float(b) < float(v) < float(d)
print("figure rectangles:", len(rects), "labels in order:",
      [int(r[6]) for r in rects] == list(range(1, 25)), f"largest drawing error: {worst:.5f} cm")

Path(sys.argv[2]).write_text(json.dumps(tables(BUILD / "pmp24.pdf")[0]), encoding="utf-8")  # the reduced rows
