"""Check the one-rule certificates using only the Python standard library."""

import argparse
import json
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path

from geometry import Coordinates, bits, proof_method, require, sparse, verify_catalog


def check_event_identity():
    """Compare coefficients in the two-hop proof for one received symbol Y.

    E, P and V denote the past on the edge, global past and receiver view.
    D is the tuple of nonneighbor demands at that receiver. The manuscript
    proves E is in V and H(Y|P,V,D) = H(Y|P) by the rectangle property.
    """
    def h(*conditions):
        context = set(conditions)
        if "P" in context:
            context = {"P"}
        if "V" in context:
            context.discard("E")
        return frozenset(context)

    def mutual_info(other, *given):
        return [(h(*given), 1), (h(other, *given), -1)]

    left = Counter({h("E"): 1, h("P"): -1})
    add(left, mutual_info("D", "V"), -1)
    right = Counter()
    add(right, mutual_info("V", "E"))
    add(right, mutual_info("P", "V", "D"))
    require(sparse(left.items()) == sparse(right.items()), "event identity failed")


def add(accumulator, terms, factor=1):
    for column, coefficient in terms:
        accumulator[column] += factor * coefficient


def reduce_by_balances(vector, basis):
    """Eliminate using equations with unit coefficient on their largest column."""
    vector = Counter(sparse(vector.items()))
    while vector:
        pivot = max(vector)
        if pivot not in basis:
            break
        add(vector, basis[pivot].items(), -vector[pivot])
        vector = Counter(sparse(vector.items()))
    return vector


class Certificate(Coordinates):
    def __init__(self, metric, layout, average):
        super().__init__(metric, layout, average)
        # Entropies use nonnegative masks. Directed rates and costs use negative columns.
        self.rate = {direction: -1 - i for direction, i in self.rate.items()}
        self.budget = {direction: -1 - i for direction, i in self.budget.items()}
        self.incident = [sum(1 << i for i, pair in enumerate(self.edges) if v in pair)
                         for v in range(self.n)]
        self.balance_basis = self.make_balances()

    @cache
    def H(self, variables):
        """Replace a source-only entropy with the sum of the independent rates."""
        closed = self.canonical(variables)
        sources = closed & self.all_sources
        if self.close(sources) == closed:
            return tuple((self.rate[a, b], 1) for j in bits(sources >> self.p)
                         for u, v in [self.demands[j]] for a, b in ((u, v), (v, u)))
        return ((closed, 1),)

    @cache
    def known_edges(self, observation):
        # Use deterministic recovery, before identifying entropies by symmetry.
        records = self.close(observation) & self.primitive_mask
        if not self.node:
            return records
        known = 0
        for v in bits(records):
            known |= self.incident[v]
        return known

    def make_balances(self):
        equations = []
        for v in range(self.n):
            terms = list(self.H(self.stars[v]))
            terms.extend((col, -1) for (source, _), col in self.rate.items() if source == v)
            terms.extend((col, -1) for (_, receiver), col in self.budget.items() if receiver == v)
            equations.append(Counter(sparse(terms)))
        for j, (u, v) in enumerate(self.edges):
            variable = 1 << j
            if self.node:
                leaves = [w for w in (u, v) if self.incident[w] == variable]
                if not leaves:
                    continue
                variable = 1 << leaves[0]
            terms = list(self.H(variable))
            terms.extend([(self.budget[u, v], -1), (self.budget[v, u], -1)])
            equations.append(Counter(sparse(terms)))
        basis = {}
        for equation in equations:
            reduced = reduce_by_balances(equation, basis)
            if reduced:
                pivot = max(reduced)
                basis[pivot] = {col: Fraction(value, reduced[pivot]) for col, value in reduced.items()}
        return basis

    def information(self, given, shared, observations):
        """Conditional total correlation, less the common records on selected edges."""
        require(type(given) is int and 0 <= given <= self.valid_mask, "bad conditioning tuple")
        require(type(shared) is int and 0 <= shared < 1 << self.ne, "bad shared-edge set")
        require(len(observations) >= 2, "two or more observations are required")
        union = given
        row = Counter()
        for operand in observations:
            require(type(operand) is int and 0 <= operand <= self.valid_mask, "bad observation")
            add(row, self.H(given | operand))
            union |= operand
        add(row, self.H(given), 1 - len(observations))
        add(row, self.H(union), -1)
        if shared:
            require(given == 0 and len(observations) == self.n,
                    "common records require unconditioned observations at every node")
            for j in bits(shared):
                u, v = self.edges[j]
                require(self.known_edges(observations[u]) & self.known_edges(observations[v]) & (1 << j),
                        "marked edge is not recoverable at both endpoints")
                add(row, [(self.budget[u, v], -1), (self.budget[v, u], -1)])
        return sparse(row.items())

    def check(self, proof):
        require(bool(proof), "empty proof")
        total = Counter()
        for instruction, multiplier in proof:
            tag, given, shared, *observations = instruction
            require(tag == "I", "expected a record inequality")
            if self.n == 7:
                require(not shared and len(observations) == 2, "expected plain conditional mutual information")
            row = self.information(given, shared, observations)
            require(isinstance(multiplier, str), "multiplier must be an exact fraction string")
            factor = Fraction(multiplier)
            require(factor > 0, "nonpositive multiplier")
            add(total, row.items(), factor)
        add(total, ((col, -self.d[u][v]) for (u, v), col in self.budget.items()))
        add(total, ((col, self.d[u][v]) for (u, v), col in self.rate.items()))
        require(not reduce_by_balances(total, self.balance_basis), "exact cost identity failed")

    def clear(self):
        self.H.cache_clear()
        self.known_edges.cache_clear()
        super().clear()


def run(path):
    check_event_identity()
    print("PASS two-hop event identity")
    catalog = json.loads((path / "catalog.json").read_bytes())
    require(catalog["format"] == "ncc-seven-eight-from-six-1", "wrong native format")
    records = {n: catalog[str(n)] for n in (7, 8)}
    metrics = {n: verify_catalog(n, records[n]) for n in (7, 8)}
    names = {"catalog.json"} | {f"p{n}_{i+1}.json" for n in (7, 8)
                               for i, r in enumerate(records[n]) if r["route"] == "entropy"}
    require({p.name for p in path.iterdir()} == names, "missing or unexpected proof")
    routes = {7: Counter(), 8: Counter()}
    row_counts = Counter()
    proven_order = 6
    print("INPUT theorem: networks with at most six coding nodes", flush=True)
    for n in (7, 8):
        for i, (metric, record) in enumerate(zip(metrics[n], records[n]), 1):
            method = proof_method(metric)
            require(record["route"] == method, f"wrong proof method for MET{n} orbit {i}")
            routes[n][method] += 1
            if method == "merge":
                require(n == proven_order + 1, "smaller networks must be verified first")
            if method != "entropy":
                continue
            checker = Certificate(metric, record["records"], record["average_symmetries"])
            try:
                proof = json.loads((path / f"p{n}_{i}.json").read_bytes())
                checker.check(proof)
                row_counts[n] += len(proof)
            except (ValueError, TypeError, IndexError) as error:
                raise ValueError(f"MET{n} orbit {i}: {error}") from error
            finally:
                checker.clear()
        proven_order = n
        print(f"PASS through {n} nodes: {len(metrics[n])} orbits, "
              f"{dict(routes[n])}, {row_counts[n]} exact rows", flush=True)
    require(row_counts == {7: 305, 8: 2648186}, "incorrect certificate row counts")
    print(json.dumps({"status": "PASS", "routes": routes, "rows_by_order": row_counts,
                      "exact_rows": sum(row_counts.values())}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path, help="directory created by certificates.py")
    run(parser.parse_args().data)
