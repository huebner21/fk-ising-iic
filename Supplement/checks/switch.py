"""Exact controls for component, marked-source and bridge identities on a four-cycle."""
from itertools import product
from fractions import Fraction as Q
from math import prod
from collections import Counter

def check(t,h): # h here is tanh of the ghost coupling
    E=[(i,(i+1)%4,t) for i in range(4)]+[(i,4,h) for i in range(4)]
    boxes=[p+(1,) for p in product((-1,1),repeat=4)]
    weights=[prod(1+w*p[i]*p[j] for i,j,w in E) for p in boxes]
    def corr(mask):
        return sum(w*prod(p[i] for i in range(5) if mask>>i&1)
                   for p,w in zip(boxes,weights))/sum(weights)
    def cov(A):
        return corr(A^12)-corr(A)*corr(12) # b=2,3
    # aggregate parity of both colors AND whether the union edge is open
    # after division by cosh(K)^2, state 4 denotes positive even/even
    coeff=[]
    for _,_,x in E:
        a,b=x.numerator,x.denominator
        coeff.append([b*b-a*a,a*b,a*b,a*a,a*a])
    def conn(q,root,skip=-1):
        m=1<<root
        for _ in range(4):
            for i,(l,r,_) in enumerate(E):
                pair=1<<l|1<<r
                if i!=skip and q[i] and m&pair:
                    m|=pair
        return m
    part=0
    mass,good,flag,tilted,bridge=Counter(),Counter(),Counter(),Counter(),0
    for q in product(range(5),repeat=8):
        A=B=0
        w=1
        for z,(u,v,_),fac in zip(q,E,coeff):
            if z&1: A^=1<<u|1<<v
            if z&2: B^=1<<u|1<<v
            w*=fac[z]
        if B: continue
        if not A: part+=w
        if A==17 and q[2] and not conn(q,0,2)&16:
            assert q[2]==1
            bridge+=w
        if A not in (29,30) or conn(q,2)&8: continue
        k=A^28
        mass[k]+=w
        S=conn(q,4)
        for i in range(4):
            if S>>i&1: flag[k,i]+=w
        if not S&3: # window W={0,1}
            good[k]+=w
            tilted[k]+=w*(1/t if q[0]&1 else t)
    assert Q(part,prod(w.denominator**2 for _,_,w in E))==(sum(weights)/16)**2
    for k in (1,2):
        assert Q(mass[k],part)==cov(k^16)
        assert tilted[k]==good[k^3] and good[k]>0
        for i in range(4):
            assert Q(flag[k,i],part)<=2*corr(17)*cov(k^(1<<i))
    assert Q(bridge,part)==t/(1-t*t)*cov(17)
    print("PASS",t,h,"good source mass",Q(good[1],part),
          "bridge probability",Q(bridge,part)/corr(17))
for t,h in [(Q(1,5),Q(1,9)),(Q(3,4),Q(2,7))]:
    check(t,h)

