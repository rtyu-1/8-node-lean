#!/usr/bin/env python3
"""Check rejection in Lean. The source witnesses are never modified."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main(root):
    name = "8_54"
    source = [list(map(int, s.split())) for s in (root / name).read_text().splitlines()]
    info = next(i for i in range(1, len(source)) if source[i][0] == 0)
    recs = next(i for i in range(1, len(source)) if source[i][0] == 1)
    eq = next(i for i in range(1, len(source)) if source[i][0] == 2 and len(source[i]) > 5)
    bal = next(i for i in range(1, len(source)) if source[i][0] == 3 and 1 <= source[i][5] <= 8)
    tests = [
        ("original", 0, 0, source[0][0]),
        ("zero denominator", 0, 0, 0),
        ("missing graph", 0, 2, 0),
        ("CMI coefficient", info, 1, source[info][1]+1),
        ("selection", recs, 2, 1),
        ("unjustified closure", eq, None, None),
        ("false node balance", bal, 5, 0),
    ]
    with TemporaryDirectory() as tmp:
        for label, i, j, value in tests:
            rows = [r[:] for r in source]
            if j is None:
                del rows[i][5:]
            else:
                rows[i][j] = value
            (Path(tmp) / name).write_text("".join(" ".join(map(str, r)) + "\n" for r in rows))
            run = subprocess.run(["lean", "--run", "RayStream.lean", tmp, "8", "54", "54"],
                                 cwd=Path(__file__).resolve().parents[1] / "lean", capture_output=True, text=True)
            if label == "original":
                ok = run.returncode == 0 and run.stdout.startswith("OK 8_54 entropy ")
            else:
                ok = run.returncode != 0 and "rejected 8_54" in run.stderr + run.stdout
            if not ok:
                raise SystemExit(f"{label} unexpected outcome {run.stdout} {run.stderr}")
            print("PASS", label, flush=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
