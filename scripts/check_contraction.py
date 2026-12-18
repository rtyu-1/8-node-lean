"""Check the unit-price path and diamond examples of the contraction bound.

Run with python3 scripts/check_contraction.py. All arithmetic is integral.
Each example fixes its directed pairings before any session is considered.
"""

from collections import Counter, deque
from itertools import permutations, product

V = "1234"
PATH = {"12", "23", "34"}
DIAMOND = PATH | {"13", "24"}


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def directions(edges):
    for x, y in sorted(edges):
        yield x, y
        yield y, x


def boundary(edges, block):
    return {e for e in edges if (e[0] in block) != (e[1] in block)}


def distances(edges, x):
    dist = {x: 0}
    queue = deque([x])
    while queue:
        v = queue.popleft()
        for a, b in directions(edges):
            if a == v and b not in dist:
                dist[b] = dist[a] + 1
                queue.append(b)
    return dist


def component(edges, removed, x):
    remaining = edges - removed
    nodes = set(distances(remaining, x))
    return nodes, {e for e in remaining if set(e) <= nodes}


class Plan:
    """Each input and output is indexed by direction and position."""

    def __init__(self, edges):
        self.edges = edges
        self.inputs, self.outputs = {}, {}
        self.quotients, self.separations = [], []
        self.links = []
        for e in edges:
            self.record(self.outputs, "raw", {e})

    def register(self, table, pos, removed, x, y):
        key = (x, y, pos)
        check(key not in table and "".join(sorted((x, y))) in removed, key)
        table[key] = component(self.edges, removed, x)

    def record(self, table, pos, removed):
        for x, y in directions(removed):
            self.register(table, pos, removed, x, y)

    def separate(self, a, b, removed):
        self.record(self.inputs, a, removed)
        self.record(self.outputs, b, removed)
        self.separations.append((a, b, removed))

    def quotient(self, a, b, blocks):
        block = {v: part for part in blocks for v in part}
        edges = set()
        for x, y in directions(self.edges):
            if block[x] == block[y]:
                continue
            self.register(self.inputs, a, boundary(self.edges, block[y]), x, y)
            self.register(self.outputs, b, boundary(self.edges, block[x]), x, y)
            edges.add((block[x], block[y]))
        self.quotients.append((a, b, block, edges))

    def pair(self, x, y, a, b):
        # Popping each occurrence enforces the unit budget on this direction.
        small, inside = self.inputs.pop((x, y, b))
        if a is not None:
            large, outside = self.outputs.pop((x, y, a))
            check(small <= large and inside <= outside, (x, y, a, b))
        # An unmatched input must vanish. Its position is forced to one
        # for sources in its sending component. A raw output has bit zero.
        if a != "raw" and a != b:
            self.links.append((small, "S" if a is None else a, b))

    def rules(self, s, t):
        check(not self.inputs, self.inputs)
        hard = {(a, b) for nodes, a, b in self.links if s in nodes}
        terms = []
        for a, b, block, edges in self.quotients:
            hard.add((a, b))
            w = distances(edges, block[s])[block[t]]
            if w:
                terms.append((a, b, w))
            else:
                hard.add((b, a))
        for a, b, removed in self.separations:
            if t in distances(self.edges - removed, s):
                hard.update([(a, b), (b, a)])
            else:
                terms.append((a, b, 1))
        return hard, terms


def path():
    plan = Plan(PATH)
    plan.quotient("a", "b", ("12", "3", "4"))
    plan.separate("c", "d", {"23"})
    plan.quotient("e", "f", ("1", "2", "34"))
    for x, y in directions({"12", "34"}):
        plan.pair(x, y, "raw", "e" if "1" in (x, y) else "a")
    for x, y, order in [("2", "3", "abcdef"), ("3", "2", "efcdab")]:
        for a, b in zip(["raw", order[1], order[3]], order[::2]):
            plan.pair(x, y, a, b)
    return plan


def diamond():
    plan = Plan(DIAMOND)
    star = {v: boundary(DIAMOND, v) for v in V}
    for v in V:
        plan.separate("p" + v, "q" + v, star[v])
    for x, y in directions(DIAMOND):
        plan.pair(x, y, "raw", "p" + y)
        plan.pair(x, y, None, "p" + x)
    # The exchange uses q2 and q3 directly. Discard the intersection.
    for v in "23":
        pos = "q" + v
        plan.record(plan.inputs, pos, star[v])
        for x, y in directions(star[v]):
            plan.pair(x, y, pos, pos)
    common, union = star["2"] & star["3"], star["2"] | star["3"]
    check(common == {"23"} and union == DIAMOND, (common, union))
    plan.record(plan.outputs, "intersection", common)
    plan.record(plan.outputs, "u", union)
    plan.separate("u", "z", union)
    for x, y in directions(union):
        plan.pair(x, y, "u", "u")
    return plan


def min_cut(hard, terms):
    total = sum(w for _, _, w in terms)
    cap = Counter({arc: total + 1 for arc in hard})
    for a, b, w in terms:
        cap["S", b] += w
        cap[a, "T"] += w
    # Augment along shortest residual paths, then verify the final cut.
    nodes = {v for arc in cap for v in arc}
    rem, flow = cap.copy(), 0
    while True:
        pred, queue = {"S": None}, deque(["S"])
        while queue:
            v = queue.popleft()
            for u in nodes:
                if u not in pred and rem[v, u] > 0:
                    pred[u] = v
                    queue.append(u)
        if "T" not in pred:
            cut = sum(w for (a, b), w in cap.items() if a in pred and b not in pred)
            check(flow == cut, (flow, cut))
            return total, cut
        v, arcs = "T", []
        while v != "S":
            arcs.append((pred[v], v))
            v = pred[v]
        amount = min(rem[e] for e in arcs)
        for a, b in arcs:
            rem[a, b] -= amount
            rem[b, a] += amount
        flow += amount


def verify(name, plan, positions):
    scores = Counter()
    for s, t in permutations(V, 2):
        hard, terms = plan.rules(s, t)
        if name == "diamond":
            # The marked node is 2. Eliminate the output u by substitution.
            lo, hi = ("q3", "q2") if "2" in (s, t) else ("q2", "q3")
            hard.add((lo, hi))
            terms = [(hi if a == "u" else a, b, w) for a, b, w in terms]
        W, cut = min_cut(hard, terms)
        best = max(sum(w * (k[b] - k[a]) for a, b, w in terms)
                   for bits in product((0, 1), repeat=len(positions))
                   for k in [dict(zip(positions, bits), S=1)]
                   if all(k[a] <= k[b] for a, b in hard))
        distance = distances(plan.edges, s)[t]
        check(W - cut == best == distance, (name, s, t, W, cut, best, distance))
        scores[best] += 1
        if (s, t) == ("1", "4"):
            print(f"{name} 1 -> 4: {W} - {cut} = {best}")
    print(f"{name}: all 12 ordered pairs verified, counts by score {dict(sorted(scores.items()))}")


if __name__ == "__main__":
    verify("path", path(), "abcdef")
    verify("diamond", diamond(), [p + v for p in "pq" for v in V] + ["z"])
