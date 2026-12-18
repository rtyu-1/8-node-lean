#!/usr/bin/env python3
"""Build packet-level certificates and check Lean output against the full catalogue."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess
import resource

from witness import Metric, bits, catalog, mask, pair, proof_method, require, witness


PACKETS = "61f9fa2fc60115a5f599f1ab9d65413da8ad3bf680084d37efeb890d0da23b24"


def line(*xs):
    return " ".join(map(str, xs))


def fact_line(value):
    w, f = value
    tag, *t = f
    if tag == "cmi":
        return line(0, w, *t)
    if tag == "rec":
        xs, q = t
        return line(1, w, q, *xs, *bits(q))
    if tag == "eq":
        x, y, path = t
        return line(2, abs(w), int(w < 0), x, y, *path)
    if tag == "bal":
        x, y, kind = t
        return line(3, abs(w), int(w < 0), x, y, kind, *bits(y))
    raise ValueError(tag)


def export(arg):
    src, out, n, i = arg
    rec = catalog(src)[str(n)][i - 1]
    m = Metric(n, rec["distances"])
    method = proof_method(m)
    require(rec["route"] == method, "wrong route")
    facts = []
    header = (0, 0, 0)
    if method == "entropy":
        d, facts = witness(src, n, i)
        header = (d, mask(pair(0, *e) for e in m.demands), mask(pair(0, *e) for e in m.edges))
    body = [line(*header, *m.values)]
    body.extend(map(fact_line, facts))
    if not facts:
        body.append("0 0 0 0 0")
    content = ("\n".join(body) + "\n").encode("ascii")
    name = f"{n}_{i}"
    (out / name).write_bytes(content)
    return f"{sha256(content).hexdigest()}  {name}\n", len(facts)


def run_lean(arg):
    root, n, lo, hi = arg
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if 0 < soft < (256 << 20):
        resource.setrlimit(resource.RLIMIT_STACK, (min(256 << 20, hard) if hard > 0 else 256 << 20, hard))
    cmd = ["lean", "-s", "262144", "--run", "RayStream.lean", str(root.resolve()), str(n), str(lo), str(hi)]
    out = root / f"{n}_{lo}_{hi}.log"
    with out.open("w") as handle:
        subprocess.run(cmd, cwd=Path(__file__).resolve().parents[1] / "lean", stdout=handle, check=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["write", "run", "compare"])
    parser.add_argument("data", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    opt = parser.parse_args()
    if opt.jobs < 1:
        parser.error("--jobs must be positive")
    opt.out.mkdir(parents=True, exist_ok=True)
    data = catalog(opt.data)
    expected = []
    jobs = []
    for n in [7, 8]:
        for i, rec in enumerate(data[str(n)], 1):
            expected.append(f"OK {n}_{i} {rec['route']} {rec['distances']}")
            jobs.append((opt.data, opt.out, n, i))
    require(len(jobs) == 3964, "wrong catalogue")
    if opt.action == "write":
        with ProcessPoolExecutor(max_workers=opt.jobs) as pool:
            results = list(pool.map(export, jobs, chunksize=4))
        total = sum(x[1] for x in results)
        manifest = "".join(x[0] for x in results).encode("ascii")
        (opt.out / "SHA256SUMS").write_bytes(manifest)
        print(f"Wrote {len(results)} entries with {total} elementary facts")
        require(sha256(manifest).hexdigest() == PACKETS, "witness hash mismatch")
        print("Witness manifest", PACKETS)
        return
    segments = [(opt.out, 7, 1, 46)]
    step = (3918 + opt.jobs - 1) // opt.jobs
    segments.extend((opt.out, 8, lo, min(3918, lo + step - 1))
                    for lo in range(1, 3919, step))
    if opt.action == "run":
        with ProcessPoolExecutor(max_workers=opt.jobs) as pool:
            list(pool.map(run_lean, segments))
    got = []
    for root, n, lo, hi in segments:
        got.extend((root / f"{n}_{lo}_{hi}.log").read_text().splitlines())
    require(len(got) == len(expected), f"wrong replay count {len(got)}")
    for a, b in zip(expected, got):
        require(a == b, f"expected {a}, got {b}")
    print("Accepted entries", len(got), dict(Counter(x.split()[2] for x in got)))
    print("Lean output", sha256(("\n".join(got) + "\n").encode()).hexdigest())
    print("PASS operational replay, all labels, routes and distances")


if __name__ == "__main__":
    main()
