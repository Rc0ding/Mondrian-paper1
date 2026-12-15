"""Assemble the arXiv submission archive (run from the repository root).

    python build_arxiv.py

Writes arxiv-pmp24.tar.gz containing pmp24.tex, the generated reduced24.tex, strips24.tex,
lengths24.tex, figure24.tex and cover24.tex, and the ancillary files in anc/. The archive is not
tracked. Run python make_figures.py first.
"""

import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent

files = {name: ROOT / name for name in
         ("pmp24.tex", "reduced24.tex", "strips24.tex", "lengths24.tex", "figure24.tex",
          "cover24.tex")}
for name in ("pmp24.json", "pmp26.json", "PerfectMondrian24.lean", "PerfectMondrian24Geom.lean",
             "README.txt", "lean-toolchain", "lakefile.toml", "check_grid.py", "check_strips.py",
             "mutants.py", "verify.py"):
    files[f"anc/{name}"] = ROOT / "anc" / name

out = ROOT / "arxiv-pmp24.tar.gz"
with tarfile.open(out, "w:gz") as tar:
    for arcname, path in files.items():
        if not path.is_file():
            raise SystemExit(f"missing {path}")
        tar.add(path, arcname=arcname)
print(f"{out.name}: {len(files)} files")
