"""Produce pmp24-fr.tex (ASCII only) from the UTF-8 source pmp24-fr.src.tex.

    python make_french.py

Accented letters become LaTeX accent commands, so the file compiles the same way under
pdfLaTeX and XeTeX (with T1 fonts, XeTeX renders some UTF-8 letters wrongly, such as the sharp s).
"""

from pathlib import Path

ROOT = Path(__file__).resolve().parent
ACCENTS = {
    "é": r"{\'e}", "è": r"{\`e}", "ê": r"{\^e}", "ë": r'{\"e}', "à": r"{\`a}", "â": r"{\^a}",
    "ç": r"{\c c}", "î": r"{\^\i}", "ï": r'{\"\i}', "ô": r"{\^o}", "ù": r"{\`u}", "û": r"{\^u}",
    "ü": r'{\"u}', "ó": r"{\'o}", "í": r"{\'\i}", "á": r"{\'a}", "ß": r"{\ss}", "É": r"{\'E}",
    "À": r"{\`A}", "œ": r"{\oe}",
}

text = (ROOT / "pmp24-fr.src.tex").read_text(encoding="utf-8")
for letter, command in ACCENTS.items():
    text = text.replace(letter, command)
left = sorted({c for c in text if ord(c) > 127})
if left:
    raise SystemExit(f"characters without a LaTeX command: {left}")
text = text.replace("SOURCE en UTF-8 : ne pas compiler directement.", "Fichier genere : ne pas modifier.")
(ROOT / "pmp24-fr.tex").write_text(text, encoding="ascii", newline="\n")
print("pmp24-fr.tex written (ASCII only)")
