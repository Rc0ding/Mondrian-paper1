"""Plant errors in the certificate and run the verifiers on every damaged copy.

    python mutants.py [anc_directory [work_directory]]

By default the directory of this file is used (it must hold pmp24.json, verify.py, check_grid.py
and check_strips.py) and the damaged copies are written to a temporary directory. Python 3.9 or
later, standard library only. A line starting with BAD is a verifier that disagrees with the
expected answer (the true certificate accepted, every damaged copy rejected).
"""
import json
import random
import subprocess
import sys
import tempfile
from pathlib import Path

anc = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
work = Path(sys.argv[2]) if len(sys.argv) > 2 else Path(tempfile.mkdtemp(prefix="pmp24-mutants-"))
work.mkdir(exist_ok=True)
good = json.loads((anc / "pmp24.json").read_text())
SCRIPTS = {name: anc / name for name in ("verify.py", "check_grid.py", "check_strips.py")}


def verdicts(data, label, flags=()):
    path = work / "mutant.json"
    path.write_text(json.dumps(data))
    out = {}
    for name, script in SCRIPTS.items():
        r = subprocess.run([sys.executable, "-I", *flags, str(script), str(path)],
                           capture_output=True, text=True)
        msg = (r.stdout if r.returncode == 0 else r.stderr).strip().splitlines()
        out[name] = (r.returncode == 0, msg[-1][:90] if msg else "")
    return out


def change(f):
    data = json.loads(json.dumps(good))
    f(data)
    return data


def report(label, data, expect=False, flags=()):
    v = verdicts(data, label, flags)
    for name, (accepted, msg) in v.items():
        print(f"  {'ok ' if accepted == expect else 'BAD'} {label:44s} {name:14s}"
              f" {'accepted' if accepted else 'rejected'}: {msg}")


print("== the true certificate")
report("original", good, True)

print("== every entry moved by +1 and by -1, and 60 random moves")
random.seed(24)
moves = [(i, j, d) for i in range(24) for j in range(4) for d in (1, -1)]
moves += [(random.randrange(24), random.randrange(4), random.choice((-1, 1)) * random.randrange(2, 10**6))
          for _ in range(60)]
wrong = []
for i, j, d in moves:
    def f(data):
        data["pieces"][i][j] += d
    for name, (accepted, msg) in verdicts(change(f), "").items():
        if accepted:
            wrong.append((name, i + 1, j, d))
print(f"  {len(moves)} mutants, wrongly accepted: {wrong}")

print("== targeted errors")


def drop(data):
    data["pieces"].pop()


def dup(data):
    data["pieces"][3] = list(data["pieces"][4])


def swap(data):
    p = data["pieces"]
    p[0][2:], p[1][2:] = p[1][2:], p[0][2:]


def rot(data):
    p = data["pieces"][7]
    p[2], p[3] = p[3], p[2]


def side(data):
    data["W"] += 1
    data["H"] += 1


def nonsquare(data):
    data["H"] += 1


for label, f in (("one rectangle removed", drop), ("one rectangle duplicated", dup),
                 ("shapes of two rectangles exchanged", swap), ("one rectangle rotated", rot),
                 ("side n+1", side), ("W different from H", nonsquare)):
    report(label, change(f))

print("== small false certificates (each breaks exactly one property)")
report("2 congruent halves of the 2-square", {"W": 2, "H": 2, "pieces": [[0, 0, 1, 2], [1, 0, 1, 2]]})
report("rotated copies (1x2 pinwheel part, 4 pieces)",
       {"W": 4, "H": 4, "pieces": [[0, 0, 4, 1], [0, 1, 1, 4 - 1 + 0], [1, 1, 3, 1], [1, 2, 3, 2]]})
report("noncongruent tiling, unequal areas",
       {"W": 3, "H": 3, "pieces": [[0, 0, 3, 1], [0, 1, 1, 2], [1, 1, 2, 2]]})
report("equal areas, rotated pair only",
       {"W": 6, "H": 6, "pieces": [[0, 0, 6, 2], [0, 2, 3, 4], [3, 2, 3, 4]]})
report("one piece = whole square", {"W": 5, "H": 5, "pieces": [[0, 0, 5, 5]]})
report("non-integer entries", {"W": 2, "H": 2, "pieces": [[0, 0, 2, 1.0], [0, 1, 2, 1]]})

print("== python -O (assert statements removed)")
report("shifted rectangle, python -O", change(lambda d: d["pieces"][4].__setitem__(0, 1386001)), False, ("-O",))
