"""First-arrival and exploration tests in irregular domains. Standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product

# A square and a six-cycle sharing a bond. This is a cubic-lattice subgraph.
# Deleting either corner or the exit leaves genuine nonrectangular domains.
edges = [(0,1),(1,2),(2,3),(3,0),(0,4),(1,5),(5,6),(4,7),(7,6)]
t = Q(3,5)
tests = Counter()


def pair(i,j):
    return (1<<i) ^ (1<<j)


def parity(m):
    b = 0
    for i, (x,y) in enumerate(edges):
        if m >> i & 1:
            b ^= pair(x,y)
    return b


def enumerate_domain(vertices, order):
    full = sum(1<<i for i,(x,y) in enumerate(edges) if {x,y} <= vertices)
    weights = defaultdict(dict)
    for m in range(1<<len(edges)):
        if m & full == m:
            weights[parity(m)][m] = t**m.bit_count()
    Z = {b:sum(w.values()) for b,w in weights.items()}
    def G(x,y):
        return Z.get(pair(x,y),0)/Z[0]
    for z in sorted(vertices - {0}):
        rows = weights[pair(0,z)]
        if not rows:
            tests['zero target masses'] += 1
            continue
        joint = Counter()
        by_trace = defaultdict(Counter)
        for mask, w in rows.items():
            pos, left, trail, skips = 0, full, [0], 0
            while pos != z:
                for i in order:
                    x,y = edges[i]
                    if pos not in (x,y) or not (left>>i & 1):
                        continue
                    left ^= 1<<i
                    if mask>>i & 1:
                        pos = x+y-pos
                        trail.append(pos)
                        break
                    skips |= 1<<i
                else:
                    raise AssertionError('trail stuck')
            tests['repeated vertices'] += int(len(set(trail)) < len(trail))
            tests['skipped edges'] += skips.bit_count()
            assert all((left>>i & 1) or {x,y}.intersection(trail)
                       for i,(x,y) in enumerate(edges) if full>>i & 1)
            assert parity(mask & left) == 0
            by_trace[tuple(trail),left][mask & left] += w
            for y,b in product(set(trail), repeat=2):
                if trail.index(y)<trail.index(b):
                    joint[y,b] += w
        for (trail,left),conditional in by_trace.items():
            expect = {m:w*t**(len(trail)-1) for m,w in weights[0].items() if m & left == m}
            assert conditional == expect
            tests['exact conditional laws'] += 1
        for y,b in product(vertices,repeat=2):
            if y!=b:
                assert joint[y,b]/Z[0] <= G(0,y)*G(y,b)*G(b,z)
                tests['ordered pairs'] += 1


for d in (set(),{2},{3},{4},{1,4},{2,5},{1,3}):
    for order in (list(range(9)),list(reversed(range(9))),[4,6,2,1,7,5,0,3,8]):
        enumerate_domain(set(range(8))-d, order)
assert all(tests[i]>0 for i in ('repeated vertices','skipped edges','zero target masses'))
print('PASS',dict(tests))
