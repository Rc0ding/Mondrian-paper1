# A perfect Mondrian partition of an integer square

Remi Sergi ([ORCID 0009-0000-2320-9948](https://orcid.org/0009-0000-2320-9948)), December 2026. DOI: [10.5281/zenodo.25240442](https://doi.org/10.5281/zenodo.25240442)

The square of side $n = 4\,435\,200$ is cut into $24$ rectangles with integer sides, all of area
$n^2/24 = 819\,624\,960\,000$, whose $48$ side lengths are pairwise distinct. No two of the
rectangles are congruent, so the conjecture that no square admits a perfect Mondrian partition
is false.

The same partition, up to a reflection of the square, was found independently by Victor Tao, who
made it public on 13 December 2026 in <https://github.com/platers/mondrian-problem>. His
repository also announces further results (among them the minimality of $24$); see the paper's
paragraph "Priority".

## Contents

| File | What it is |
|---|---|
| `pmp24.pdf`, `pmp24-fr.pdf` | the paper, in English and in French (6 pages each) |
| `pmp24.tex` | English source (ASCII) |
| `pmp24-fr.src.tex` | French source (UTF-8); `make_french.py` turns it into `pmp24-fr.tex` (ASCII) |
| `reduced24.tex`, `strips24.tex`, `lengths24.tex`, `figure24.tex`, `cover24.tex` | tables and figures, generated from `anc/pmp24.json` by `make_figures.py` |
| `anc/` | ancillary files: the certificates, three verification programs, the mutation test, two Lean 4 files; see `anc/README.txt` |
| `verif/frompdf.py` | reads the tables back from the two PDFs and compares them with the JSON, the Lean file and the figure |
| `verif/fresh.py` | a separate check of a list of rectangles (bounds, areas, overlaps, coverage, distinct lengths) |
| `build_arxiv.py` | writes `arxiv-pmp24.tar.gz`, the arXiv submission (source and `anc/`) |

## Build

```
python make_figures.py        # regenerates the five .tex inputs from anc/pmp24.json
python make_french.py         # regenerates pmp24-fr.tex
pdflatex pmp24 && pdflatex pmp24
pdflatex pmp24-fr && pdflatex pmp24-fr
```

## Checks

Python 3.9 or later, standard library only (`verif/frompdf.py` also needs PyMuPDF).

```
cd anc
python verify.py                     # both certificates: bounds, areas, shapes, disjointness, coverage
python check_grid.py pmp24.json      # coverage on the grid of all cut lines
python check_strips.py pmp24.json    # the hand proof of Section 3 of the paper
python mutants.py                    # damaged copies of pmp24.json must all be rejected (no line starts with BAD)
cd ..
python verif/frompdf.py . rows.json  # tables printed in the PDFs = JSON = Lean file = figure
```

The Lean files and how to check them (Lean v4.35.0-rc4, Mathlib commit
`9454a4c25a2b923eb55dba3098f2d6ae0484d09b`) are described in `anc/README.txt`.

## Citation

R. Sergi, *A perfect Mondrian partition of an integer square*, preprint, Zenodo, 2026.
<https://doi.org/10.5281/zenodo.25240442>

## License

Copyright 2026 Remi Sergi. Everything in this repository (the paper, its sources, the data, the
programs and the Lean files) is licensed under the Creative Commons Attribution 4.0 International
License (CC BY 4.0): see `LICENSE`, or <https://creativecommons.org/licenses/by/4.0/>. To give
credit, cite the paper as above.
