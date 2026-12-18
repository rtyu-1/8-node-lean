#!/usr/bin/env python3
"""Expand an entropy certificate into unsymmetrized packet facts.

These witnesses are replayable by the Lean checker. Each invocation
also checks the expanded integer sum in ordinary Python.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import cache, reduce
from hashlib import sha256
import json
from math import lcm
from operator import or_
from pathlib import Path

from certificates import CATALOG
from check import Certificate, add, sparse
from geometry import Metric, bits, proof_method, require

SOURCE = (1 << 64) - 1


def bit(b, u, v):
    return 1 << (b + 8 * u + v)


def pair(b, u, v):
    return bit(b, u, v) | bit(b, v, u)


def mask(parts):
    return reduce(or_, parts, 0)


@cache
def catalog(root):
    data = (root / "catalog.json").read_bytes()
    require(sha256(data).hexdigest() == CATALOG, "catalog hash mismatch")
    return json.loads(data)


def balances(c):
    for v in range(c.n):
        eq = list(c.H(c.stars[v]))
        eq.extend((j, -1) for (u, _), j in c.rate.items() if u == v)
        eq.extend((j, -1) for (_, w), j in c.budget.items() if w == v)
        yield sparse(eq)
    for j, (u, v) in enumerate(c.edges):
        var = 1 << j
        if c.node:
            leaves = [w for w in (u, v) if c.incident[w] == var]
            if not leaves:
                continue
            var = 1 << leaves[0]
        yield sparse([*c.H(var), (c.budget[u, v], -1), (c.budget[v, u], -1)])


def solve(equations, gap):
    """Track the coefficients of the original balance identities during elimination."""
    basis = {}

    def reduce_row(row, coeff):
        row = Counter(row)
        for pivot in sorted(basis, reverse=True):
            t = row[pivot]
            if t:
                terms, mult = basis[pivot]
                add(row, terms.items(), -t)
                add(coeff, mult.items(), -t)
        return sparse(row.items()), sparse(coeff.items())

    for i, eq in enumerate(equations):
        row, mult = reduce_row(eq, Counter({i: 1}))
        if row:
            p = max(row)
            factor = Fraction(1, row[p])
            basis[p] = ({j: factor * v for j, v in row.items()},
                        {j: factor * v for j, v in mult.items()})
    rest, residual = reduce_row(gap, Counter())
    require(not rest, "cost identity has a nonzero residual")
    return [(abs(v), {j: x if v < 0 else -x for j, x in equations[i].items()})
            for i, v in sorted(residual.items())]


def equations(c):
    for u in range(c.n):
        yield 1 + u
    for j, (u, v) in enumerate(c.edges):
        if not c.node or 1 << j in (c.incident[u], c.incident[v]):
            yield 9 + 8 * u + v


def solve_balances(c, raw):
    target = sparse([(j, c.d[u][v]) for (u, v), j in c.budget.items()] +
                    [(j, -c.d[u][v]) for (u, v), j in c.rate.items()])
    weights = [Fraction(factor) for _, factor in raw]
    scale = lcm(*(w.denominator for w in weights))
    gap = Counter({j: a * scale for j, a in target.items()})
    for ((tag, z, q, *xs), _), w in zip(raw, weights):
        require(tag == "I" and (q or len(xs) == 2) and w > 0, "bad input row")
        add(gap, c.information(z, q, xs).items(), -w.numerator * (scale // w.denominator))
    eqs = list(balances(c))
    tags = list(equations(c))
    require(len(eqs) == len(tags), "balance ordering")
    # solve gives signed equations. Identical equations in the averaged
    # system can use any representative of their common orbit.
    chosen = []
    for w, row in solve(eqs, gap):
        for eq, tag in zip(eqs, tags):
            if row == eq:
                chosen.append((w, tag))
                break
            if row == {k: -v for k, v in eq.items()}:
                chosen.append((-w, tag))
                break
        else:
            raise ValueError("unknown balance")
    extra = lcm(*(w.denominator for w, _ in chosen))
    return scale * extra, [w.numerator * (scale // w.denominator) * extra for w in weights], [
        (w.numerator * (extra // w.denominator), tag) for w, tag in chosen]


def expand(c, raw, weights, chosen):
    """Sum over metric automorphisms, permuting endpoints as well as masks."""
    for perm in c.aut:
        edges = [pair(64, perm[u], perm[v]) for u, v in c.edges]
        demands = [pair(0, perm[u], perm[v]) for u, v in c.demands]
        stars = [mask(edges[j] for j in bits(i)) for i in c.incident]
        table = (stars if c.node else edges) + demands

        @cache
        def obs(q):
            return mask(table[j] for j in bits(q))

        for ((_, z, q, *xs), _), weight in zip(raw, weights):
            if q:
                args = [0] * c.n
                for u, x in enumerate(xs):
                    args[perm[u]] = obs(c.close(x))
                yield weight, ("rec", args, mask(edges[j] for j in bits(q)))
            else:
                yield weight, ("cmi", obs(xs[0]), obs(xs[1]), obs(z))
        for weight, tag in chosen:
            if tag <= 8:
                u = tag - 1
                y = mask(bit(0, perm[u], perm[v]) for v in range(c.n) if (u, v) in c.rate)
                y |= mask(bit(64, perm[v], perm[u]) for v in range(c.n) if (v, u) in c.budget)
                yield weight, ("bal", stars[u], y, 1 + perm[u])
            else:
                u, v = divmod(tag - 9, 8)
                x = pair(64, perm[u], perm[v])
                yield weight, ("bal", x, x, 9 + 8 * perm[u] + perm[v])


class Cuts:
    """Close a mask by replaying components of the unknown edge graph."""
    def __init__(self, c):
        self.n = c.n
        self.edges = [(u, v, pair(64, u, v)) for u, v in c.edges]
        self.demands = [(u, v, pair(0, u, v)) for u, v in c.demands]
        self.sides = {}

    def side(self, u):
        if u not in self.sides:
            boundary = internal = separated = sources = 0
            for i, j, x in self.edges:
                if (u >> i ^ u >> j) & 1:
                    boundary |= x
                elif u >> i & 1:
                    internal |= x
            for i, j, x in self.demands:
                if (u >> i ^ u >> j) & 1:
                    separated |= x
                elif u >> i & 1:
                    sources |= x
            self.sides[u] = boundary, separated, sources, internal
        return self.sides[u]

    def step(self, q, u):
        boundary, separated, sources, internal = self.side(u)
        require(q & boundary == boundary, "missing crossing packet")
        q |= separated
        if q & sources == sources:
            q |= internal
        return q

    def close(self, q):
        path = []
        while True:
            parts = [1 << i for i in range(self.n)]
            for i, j, x in self.edges:
                if (q & x) != x and parts[i] != parts[j]:
                    merged = parts[i] | parts[j]
                    for k in range(self.n):
                        if merged >> k & 1:
                            parts[k] = merged
            before = q
            for u in dict.fromkeys(parts):
                new = self.step(q, u)
                if new != q:
                    path.append(u)
                    q = new
            if before == q:
                return q, path


def collect(items):
    """Expand into separate entropy columns and singleton loads."""
    h, units = Counter(), Counter()
    for w, fact in items:
        require(type(w) is int and w != 0, "bad integer weight")
        tag = fact[0]
        if tag == "cmi":
            _, x, y, z = fact
            require(w > 0, "negative CMI")
            h[x | z] += w
            h[y | z] += w
            h[z] -= w
            h[x | y | z] -= w
        elif tag == "rec":
            _, xs, q = fact
            require(w > 0, "negative records weight")
            for x in xs:
                h[x] += w
            h[mask(xs)] -= w
            units[q] -= w
        elif tag == "bal":
            _, x, y, _ = fact
            h[x] += w
            units[y] -= w
        elif tag == "eq":
            _, x, y, _ = fact
            h[x] += w
            h[y] -= w
        else:
            raise ValueError("unknown fact")
    individual = Counter()
    for q, w in units.items():
        for j in bits(q):
            individual[j] += w
    return {k: v for k, v in h.items() if v}, {k: v for k, v in individual.items() if v}


def eliminate(cuts, items):
    residual, _ = collect(items)
    closed = Counter()
    for x, w in residual.items():
        y, path = cuts.close(x)
        if x != y:
            items.append((-w, ("eq", x, y, path)))
        closed[y] += w
    for y, w in closed.items():
        if not w:
            continue
        x = y & SOURCE
        if x != y:
            target, path = cuts.close(x)
            require(target == y, f"unmatched entropy coordinate {y}")
            items.append((w, ("eq", x, y, path)))
        items.append((-w, ("bal", x, x, 0)))


def verify(c, cuts, denom, items):
    """Check all emitted facts and the complete unsymmetrized identity."""
    for _, fact in items:
        if fact[0] == "eq":
            _, x, y, path = fact
            require(x & y == x and reduce(cuts.step, path, x) == y, "cut chain")
        elif fact[0] == "rec":
            _, xs, q = fact
            require(len(xs) == c.n and not q & SOURCE, "selection")
            for j in bits(q):
                u, v = divmod(j - 64, 8)
                require((xs[u] & xs[v]) >> j & 1, "missing endpoint observation")
        elif fact[0] == "bal":
            _, x, y, kind = fact
            if kind == 0:
                require(x == y and x <= SOURCE, "independence")
            elif kind <= 8:
                u = kind - 1
                star = mask(pair(64, a, b) for a, b in c.edges if u in (a, b))
                due = mask(bit(0, a, b) for a, b in c.rate if a == u)
                due |= mask(bit(64, a, b) for a, b in c.budget if b == u)
                require((x, y) == (star, due), "node balance")
            else:
                u, v = divmod(kind - 9, 8)
                require(x == y == pair(64, u, v) and (u, v) in c.budget, "edge balance")
    h, units = collect(items)
    expected = {8*u+v: -denom * c.d[u][v] for u, v in c.rate}
    expected.update({64+8*u+v: denom * c.d[u][v] for u, v in c.budget})
    require(not h, "entropy residual")
    require(units == expected, "directional cost residual")


def witness(root: Path, n: int, i: int):
    """Return a positive denominator and a list of signed integer facts."""
    root = Path(root)
    require(n in (7, 8) and i >= 1, "invalid orbit")
    r = catalog(root)[str(n)][i - 1]
    m = Metric(n, r["distances"])
    require(r["route"] == proof_method(m) == "entropy", "not an entropy case")
    raw = json.loads((root / f"p{n}_{i}.json").read_bytes())
    c = Certificate(m, r["records"], r["average_symmetries"])
    try:
        scale, weights, chosen = solve_balances(c, raw)
        denom = scale * len(c.aut)
        require(denom > 0, "nonpositive scale")
        items = list(expand(c, raw, weights, chosen))
        cuts = Cuts(c)
        eliminate(cuts, items)
        verify(c, cuts, denom, items)
        return denom, items
    finally:
        c.clear()


def audit(arg):
    root, n, i = arg
    try:
        _, items = witness(root, n, i)
    except Exception as error:
        raise ValueError(f"MET{n} orbit {i}") from error
    return Counter(fact[0] for _, fact in items)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--cases", default="all", help="all, or comma-separated 7_22,8_3209 etc.")
    opt = parser.parse_args()
    cases = [(opt.root, n, i) for n in (7, 8)
             for i, r in enumerate(catalog(opt.root)[str(n)], 1) if r["route"] == "entropy"]
    if opt.cases != "all":
        selected = set(opt.cases.split(","))
        cases = [a for a in cases if f"{a[1]}_{a[2]}" in selected]
        require(len(cases) == len(selected), "unknown case")
    counts = Counter()
    with ProcessPoolExecutor(max_workers=opt.jobs) as executor:
        for j, result in enumerate(executor.map(audit, cases), 1):
            counts.update(result)
            if j % 100 == 0:
                print(j, dict(counts), flush=True)
    print(f"PASS {len(cases)} cases", dict(counts))


if __name__ == "__main__":
    main()
