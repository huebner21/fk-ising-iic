"""Exact finite FK checks on the graph of a cube. Stdlib Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import prod

# t=1/3, p=2t/(1+t)=1/2, integer FK weights 2^{#components}.
edges = [(i,i^(1<<k)) for k in range(3) for i in range(8) if not i&(1<<k)]
V = frozenset(range(8))
def bits(n):
    return [i for i in range(8) if n&(1<<i)]

@lru_cache(None)
def fk(domain):
    links = [(i,j) for i,j in edges if i in domain and j in domain]
    ans = []
    for mask in range(1<<len(links)):
        cl = {i:frozenset({i}) for i in domain}
        for k,(i,j) in enumerate(links):
            if mask>>k&1:
                s = cl[i]|cl[j]
                for x in s:
                    cl[x] = s
        ans.append((cl,2**len(set(cl.values()))))
    return ans

@lru_cache(None)
def spin(domain):
    # independent computation on spins, with weight product (3+sigma_i sigma_j)
    links = [(i,j) for i,j in edges if i in domain and j in domain]
    c = Counter()
    for x in product((-1,1), repeat=len(domain)):
        a = dict(zip(domain,x))
        w = prod(3+a[i]*a[j] for i,j in links)
        for i in domain:
            for j in domain:
                c[i,j] += a[i]*a[j]*w
    return {ij:Q(v,c[ij[0],ij[0]]) for ij,v in c.items()}

whole=fk(V)
Z=sum(w for _,w in whole)
cases=0
for ends in [(1,3,7),(4,5,6,7)]:
    hit = [Q(sum(w for C,w in whole if C[a].intersection(ends)),Z) for a in range(8)]
    for order in permutations(ends):
        for root in set(range(8))-set(ends):
            weights=Counter()
            for C,w in whole:
                gone=frozenset()
                for z in order:
                    if z not in gone and root not in gone:
                        weights[V-gone,z] += w
                    gone |= C[z]
            p=Q(0)
            bad=[Q(0)]*8
            switched=[Q(0)]*8
            for (D,z),w in weights.items():
                c=spin(D)
                q=w*c[root,z]/Z
                p+=q
                for u in range(8):
                    if u not in D:
                        bad[u]+=q
                    else:
                        switched[u]+=w*c[root,u]*c[u,z]/Z
            assert p==hit[root]
            assert all(bad[u]<=p*hit[u] for u in range(8))
            assert all(switched[u]<=spin(V)[root,u]*hit[u] for u in range(8))
            assert switched[root]==p
            cases+=1
print("PASS",cases,"root and order tests, 4096 FK configurations, t=1/3")
print("face hit from 0",hit[0],"last face target set",ends)

