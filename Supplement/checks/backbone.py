"""Exact parity enumeration for the two backbone inequalities and off-trail visits.
Use a 3 by 2 grid. Every edge occurs once. The test distances are graph distances.
"""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product

V = range(6)
edges = [(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)]
M = range(1 << len(edges))
t = F(3,5)
nbr = {i: [j for j in V if (i,j) in edges or (j,i) in edges] for i in V}
lab = defaultdict(list)


def boundary(i,j):
    return (1 << i) ^ (1 << j)


def cluster(mask):
    s = {0}
    while True:
        n = len(s)
        for k,(i,j) in enumerate(edges):
            if mask >> k & 1 and (i in s or j in s):
                s.update((i,j))
        if n == len(s):
            return s


def trail(mask,z,reverse):
    i = 0
    seen = {i}
    while i != z:
        for k in sorted(range(len(edges)),reverse=reverse):
            a,b = edges[k]
            if mask >> k & 1 and i in (a,b):
                mask ^= 1 << k
                i = a+b-i
                seen.add(i)
                break
        else:
            raise AssertionError("trail stuck")
    return seen


for m in M:
    s = 0
    for k,(i,j) in enumerate(edges):
        if m >> k & 1:
            s ^= boundary(i,j)
    lab[s].append((m,t**m.bit_count()))

Z = {b:sum(w for _,w in L) for b,L in lab.items()}
G = {(i,j):Z[boundary(i,j)]/Z[0] for i,j in product(V,repeat=2)}
assert G[0,0] == 1
num = nonzero = 0
for z,rev in product(range(1,6),[False,True]):
    J = defaultdict(F)
    miss = defaultdict(F)
    I = defaultdict(F)
    for m,w in lab[boundary(0,z)]:
        path = trail(m,z,rev)
        mass = w/Z[boundary(0,z)]
        for y,b in product(path, repeat=2):
            J[y,b] += mass
        for n,q in lab[0]:
            # Closed parity on both colours still permits a positive even count.
            # The probability that at least one appears is 1-sech(K)^2 = t^2.
            free = ((1<<len(edges))-1) ^ (m|n)
            extra = free
            while True:
                k = extra.bit_count()
                wt = mass*q/Z[0]*(t*t)**k*(1-t*t)**(free.bit_count()-k)
                for u in cluster(m|n|extra):
                    I[u] += wt
                    if u not in path and not path.intersection(nbr[u]):
                        miss[u] += wt
                if extra == 0:
                    break
                extra = (extra-1) & free
    a = {u:G[u,z]/G[0,z] for u in V}
    for y,b in product(V,repeat=2):
        assert J[y,b] <= G[y,b]*(G[0,y]*a[b]+G[0,b]*a[y])
        num += 1
    for u in V:
        assert J[u,u] <= I[u] == G[0,u]*a[u]
        bound = sum(J[y,y]*sum(G[u,x]**2 for x in nbr[y])
                    for y in V if u != y and y not in nbr[u])
        assert 0 <= miss[u] <= bound
        nonzero += int(miss[u] > 0)
assert nonzero > 0
print("PASS",num,"joint trail bounds, 60 site and off-trail bounds,",nonzero,
      "strictly positive off-trail cases")

