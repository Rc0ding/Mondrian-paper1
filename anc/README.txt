Ancillary files for "A perfect Mondrian partition of an integer square" (24 rectangles)

Certificates (JSON). "W" = "H" is the side of the square; each row of "pieces" is
[x, y, width, height] of a rectangle, from the lower left corner of the square.
  pmp24.json   24 rectangles, side 4435200 (Theorem 1)
  pmp26.json   26 rectangles, side 2402400 (a smaller square, mentioned in the remarks)

Checks (Python 3.9 or later, standard library only; run inside this directory).
  python verify.py                  bounds, equal areas, shapes distinct up to rotation,
                                    pairwise disjointness, slab-by-slab coverage (both certificates)
  python check_grid.py pmp24.json   independent check on the coarse grid of all cut lines
  python check_strips.py pmp24.json redoes the hand proof of Section 3: the factors 275 and 672,
                                    the 13 strips, the divisibility argument, the 48 distinct lengths
  python mutants.py                 runs the three programs on damaged copies of pmp24.json; every
                                    damaged copy must be rejected (a line starting with BAD is an error)

Formal proofs (Lean 4 + Mathlib).
  PerfectMondrian24.lean            self-contained; proves PMP.Certificate.perfect_24 (unit cells)
  PerfectMondrian24Geom.lean        the same file, plus PMP.theorem_one: Theorem 1 for closed
                                    rectangles of the plane (union, disjoint interiors, no isometry
                                    between two of them, 48 distinct lengths)
  lean-toolchain, lakefile.toml     Lean v4.35.0-rc4 and Mathlib commit
                                    9454a4c25a2b923eb55dba3098f2d6ae0484d09b
To check them (inside this directory, with elan installed; Lake writes lake-manifest.json itself):
  lake exe cache get
  lake env lean PerfectMondrian24.lean
  lake env lean PerfectMondrian24Geom.lean
Each file ends with #print axioms; the expected answer is propext, Classical.choice, Quot.sound only.
