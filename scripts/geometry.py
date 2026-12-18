"""Reconstruct the metric catalog, transcript closure and symmetry coordinates."""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import factorial, gcd


def require(condition, message):
    """所有检查均显式抛出异常；python -O 不会关闭核验。"""
    if not condition:
        raise ValueError(message)


def sparse(terms):
    """合并同列系数，去掉零项；输入为 (列编号, 系数) 序列。"""
    result = Counter()
    for column, value in terms:
        result[column] += value
    return {column: value for column, value in result.items() if value}


def bits(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


class Metric:
    """从整数距离向量重建度量、不可约边、最大点对及精确对称群。"""

    def __init__(self, n, values):
        self.n = n
        self.pairs = list(combinations(range(n), 2))
        require(len(values) == len(self.pairs), "wrong metric dimension")
        require(all(type(v) is int and v >= 0 for v in values), "invalid distance")
        require(gcd(*values) == 1, "ray is not primitive")
        self.values = values
        self.d = [[0] * n for _ in range(n)]
        for (u, v), distance in zip(self.pairs, values):
            self.d[u][v] = self.d[v][u] = distance
        d = self.d
        require(all(d[u][v] <= d[u][w] + d[w][v]
                    for u, v in self.pairs for w in range(n)), "triangle inequality")
        self.positive = all(values)
        self.edges = [(u, v) for u, v in self.pairs if all(
            d[u][v] < d[u][w] + d[w][v] for w in range(n) if w not in (u, v))]
        self.demands = [(u, v) for u, v in self.pairs if d[u][v] > 0 and all(
            d[u][v] + d[v][w] > d[u][w] and d[u][v] + d[u][w] > d[v][w]
            for w in range(n) if w not in (u, v))]
        profiles = [tuple(sorted(row)) for row in d]
        self.groups = [[i for i, p in enumerate(profiles) if p == profile]
                       for profile in sorted(set(profiles))]

    def relabelings(self):
        for choices in product(*(permutations(group) for group in self.groups)):
            yield choices

    def canonical(self):
        """用顶点距离轮廓分组求规范代表；分组顺序不依赖原顶点编号。"""
        best, multiplicity = None, 0
        for choices in self.relabelings():
            order = [v for group in choices for v in group]
            key = tuple(self.d[order[u]][order[v]] for u, v in self.pairs)
            if best is None or key < best:
                best, multiplicity = key, 1
            elif key == best:
                multiplicity += 1
        return best, multiplicity

    def automorphisms(self):
        result = []
        for choices in self.relabelings():
            p = list(range(self.n))
            for group, choice in zip(self.groups, choices):
                for u, v in zip(group, choice):
                    p[u] = v
            if all(self.d[u][v] == self.d[p[u]][p[v]] for u, v in self.pairs):
                result.append(tuple(p))
        return result

    def extreme(self):
        """模素数消元证明紧三角式的有理秩至少为维数减一。

        非零距离向量本身属于有理核，故秩至多为维数减一；两界结合，
        证明此处紧面的交确实是一条极射线。模运算不是浮点近似。
        """
        prime, dimension = 1000003, len(self.pairs)
        index = {pair: i for i, pair in enumerate(self.pairs)}
        basis = {}
        for a, b, c in combinations(range(self.n), 3):
            triangle = (index[a, b], index[a, c], index[b, c])
            for negative in triangle:
                if sum(self.values[i] * (-1 if i == negative else 1)
                       for i in triangle):
                    continue
                row = [0] * dimension
                for i in triangle:
                    row[i] = (-1 if i == negative else 1) % prime
                for column in range(dimension):
                    if not row[column]:
                        continue
                    if column not in basis:
                        inverse = pow(row[column], -1, prime)
                        basis[column] = [x * inverse % prime for x in row]
                        break
                    factor = row[column]
                    row = [(x - factor * y) % prime
                           for x, y in zip(row, basis[column])]
                if len(basis) == dimension - 1:
                    return
        raise ValueError("tight triangles do not establish extremality")

    def geometry(self):
        """验证不可约边的最短路恰为原度量，且每个点对可延长至最大点对。"""
        require(self.positive, "entropy proof requires positive distances")
        d, n = self.d, self.n
        infinity = sum(self.values) + 1
        paths = [[0 if u == v else infinity for v in range(n)] for u in range(n)]
        for u, v in self.edges:
            paths[u][v] = paths[v][u] = d[u][v]
        for w, u, v in product(range(n), repeat=3):
            paths[u][v] = min(paths[u][v], paths[u][w] + paths[w][v])
        require(paths == d, "primitive edges do not realize metric")
        require(all(any(d[a][s] + d[s][t] + d[t][b] == d[a][b] or
                        d[a][t] + d[t][s] + d[s][b] == d[a][b]
                        for a, b in self.demands) for s, t in self.pairs),
                "a pair cannot extend to a maximal demand")


def verify_catalog(n, records):
    """验证所有代表极性、互不同构与轨道大小；返回重建后的度量列表。"""
    expected_orbits, expected_rays = {7: (46, 55226), 8: (3918, 119269588)}[n]
    require(len(records) == expected_orbits, "incomplete orbit catalog")
    metrics, seen, rays = [], set(), 0
    for orbit, record in enumerate(records, 1):
        metric = Metric(n, record["distances"])
        metric.extreme()
        canonical, automorphisms = metric.canonical()
        require(canonical not in seen, f"duplicate MET{n} orbit {orbit}")
        seen.add(canonical)
        require(factorial(n) % automorphisms == 0, "invalid stabilizer order")
        rays += factorial(n) // automorphisms
        if metric.positive:
            metric.geometry()
        metrics.append(metric)
    require(rays == expected_rays, f"MET{n} ray total differs from classification")
    print(f"PASS MET{n}: {len(seen)} distinct extreme orbits; {rays:,} rays", flush=True)
    return metrics


class Coordinates:
    """The first p bits encode observations, the remaining k bits encode sources."""

    def __init__(self, metric, layout, average):
        require(layout in {"node", "edge"} and type(average) is bool, "invalid observation layout")
        require(metric.positive, "entropy proof requires a positive metric")
        self.n, self.d = metric.n, metric.d
        self.edges, self.demands = metric.edges, metric.demands
        self.ne, self.k = len(self.edges), len(self.demands)
        self.node = layout == "node"
        self.symmetric = average
        self.p = self.n if self.node else self.ne
        self.primitive_mask = (1 << self.p) - 1
        self.all_sources = ((1 << self.k) - 1) << self.p
        self.valid_mask = (1 << (self.p + self.k)) - 1
        self.stars = [1 << v if self.node else sum(
            1 << i for i, edge in enumerate(self.edges) if v in edge) for v in range(self.n)]
        self.aut = metric.automorphisms() if self.symmetric else [tuple(range(self.n))]
        lookup_e = {e: i for i, e in enumerate(self.edges)}
        lookup_s = {e: i for i, e in enumerate(self.demands)}
        self.primitive_perms = []
        for p in self.aut:
            primitives = tuple(p) if self.node else tuple(
                lookup_e[tuple(sorted((p[u], p[v])))] for u, v in self.edges)
            sources = tuple(self.p + lookup_s[tuple(sorted((p[u], p[v])))]
                            for u, v in self.demands)
            self.primitive_perms.append(primitives + sources)
        self.rate = self.directed_coordinates(self.demands, 0)
        self.budget = self.directed_coordinates(self.edges, len(set(self.rate.values())))

    def directed_coordinates(self, pairs, start):
        """给有序点对编号；对称模型中同一群轨道使用同一列。"""
        directed = [(a, b) for u, v in pairs for a, b in ((u, v), (v, u))]
        if not self.symmetric:
            return {e: start + i for i, e in enumerate(directed)}
        rep = {e: min((p[e[0]], p[e[1]]) for p in self.aut) for e in directed}
        index = {e: start + i for i, e in enumerate(sorted(set(rep.values())))}
        return {e: index[r] for e, r in rep.items()}

    @cache
    def components(self, observed):
        """删除已观察的节点或边，返回剩余图的连通分量。"""
        unseen = set(range(self.n)) - (set(bits(observed)) if self.node else set())
        groups = []
        while unseen:
            group = {min(unseen)}
            while True:
                expanded = group | {v for i, edge in enumerate(self.edges)
                                    if (self.node or not observed >> i & 1)
                                    and any(u in group for u in edge)
                                    for v in edge if v in unseen}
                if expanded == group:
                    break
                group = expanded
            unseen -= group
            groups.append(frozenset(group))
        return tuple(groups)

    @cache
    def close(self, mask):
        """反复恢复被分离的消息与已知全部相关消息的分量记录，直到不再增长。"""
        require(type(mask) is int and 0 <= mask <= self.valid_mask, "invalid entropy mask")
        while True:
            previous = mask
            groups = self.components(mask & self.primitive_mask)
            owner = {v: i for i, group in enumerate(groups) for v in group}
            for j, (u, v) in enumerate(self.demands):
                if u not in owner or v not in owner or owner[u] != owner[v]:
                    mask |= 1 << (self.p + j)
            for group in groups:
                incident = [j for j, (u, v) in enumerate(self.demands) if u in group or v in group]
                if all(mask >> (self.p + j) & 1 for j in incident):
                    mask |= (sum(1 << v for v in group) if self.node else sum(
                        1 << i for i, (u, v) in enumerate(self.edges) if u in group and v in group))
            if mask == previous:
                return mask

    @cache
    def canonical(self, mask):
        closed = self.close(mask)
        if not self.symmetric:
            return closed
        return min(sum(1 << p[i] for i in bits(closed)) for p in self.primitive_perms)

    def clear(self):
        # 方法缓存属于进程；每份证书结束后释放其掩码，避免内存累积。
        self.components.cache_clear()
        self.close.cache_clear()
        self.canonical.cache_clear()


def equal_distance_pair(metric):
    """Return a pair with identical distances to each other node, if any."""
    d = metric.d
    return next(((u, v) for u, v in metric.pairs
                 if all(d[u][w] == d[v][w] for w in range(metric.n) if w not in (u, v))),
                None)


def proof_method(metric):
    """Choose the first applicable argument using only the distances."""
    if equal_distance_pair(metric) is not None:
        return "merge"
    price = min(metric.values)
    if (metric.positive and all(metric.d[u][v] == price for u, v in metric.edges)
            and all(metric.d[u][v] == 2 * price for u, v in metric.demands)):
        return "twohop"
    return "entropy"
