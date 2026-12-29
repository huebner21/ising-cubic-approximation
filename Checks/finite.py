"""Exact finite controls for the path bound, the grid sum and the replacement chain."""
from itertools import product, permutations, combinations
from math import prod, isqrt
from fractions import Fraction as F

assert __debug__
nodes = tuple(range(4))
edges = list(combinations(nodes, 2))
samples = list(product((-1, 1), repeat=4))
minors = pairs = 0
states = {}
# In the marked four-spin derivative C^uv the common denominator is Z^2.
for t in product((0, 1, 3), repeat=6):
    weights = [prod(4 + a*z[i]*z[j] for (i,j),a in zip(edges,t)) for z in samples]
    Z = sum(weights)
    def moment(*sites):
        return sum(w*prod(z[i] for i in sites) for z,w in zip(samples,weights))
    G = [[moment(i,j) for j in nodes] for i in nodes]
    states[t] = (Z,[G[i][j] for i,j in edges])
    for u,v in edges:
        C = [[G[i][u]*G[j][v] + G[i][v]*G[j][u] - Z*moment(i,j,u,v)
              + G[u][v]*G[i][j] for j in nodes] for i in nodes]
        for n in range(1,5):
            for I in combinations(nodes,n):
                det=0
                for p in permutations(I):
                    parity=sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
                    det+=(-1)**parity*prod(C[i][j] for i,j in zip(I,p))
                assert det>=0
                minors+=1
scale=10**14
ordered=[(lo,hi) for lo in (0,1,3) for hi in (0,1,3) if lo<=hi]
for assignment in product(ordered,repeat=6):
    lo,hi=zip(*assignment)
    z0,g0=states[lo]
    z1,g1=states[hi]
    den=z0*z1
    d=[x*z0-y*z1 for x,y in zip(g1,g0)]
    assert min(d)>=0
    a=min(g1)*z0
    S=sum(isqrt(d[i]*scale**2//den) for i in (0,3,5))
    assert (a**3-max(0,a-max(d))**3)*scale**2<=3*S*S*den**3
    pairs+=1
assert (minors,pairs)==(65610,46656)
print("DSS principal minors and nested pairs:",minors,pairs)
# Test the decreasing-row inequality on every indicator of an initial interval.
cases=0
for L in range(2,66,2):
    M=4*L*L
    h=M//L
    for radius in range(M//2+1):
        left=h*min(L-1,2*(radius//h))
        right=min(M,1+2*radius)
        assert left<=right
        cases+=1
print("Fourier grid extreme rows:",cases)
# Finite replacement D at tanh(K)=1/5, ungrouped spin sum.
Z=T=0
for z in product((-1,1), repeat=12):
    w=prod(5+z[i]*z[j] for i in range(6) for j in range(6,12) if (i,j)!=(0,6))
    Z+=w
    T+=w*z[0]*z[6]
s=F(T,25*Z)
assert s==F(80009168901410011,6644553341946171875)
assert 2*3**1000*25**4000 > 10**11*6**25*32**4000
assert F(5)*F(21,50)**4/(1-4*F(21,50)**2)==F(194481,368000)
print("Exact effective variable",s)
print("degree / k / upper bound for t^2 Y")
for d in range(2, 17):
    k, t, b = 1, F(21,50), 2*d-1
    while True:
        u=t**(k+1)
        if (b-1)*u < 1 and t*t*b*u < F(3,5)*(1-(b-1)*u):
            break
        k += 1
    assert k==1 or d>=4
    print(d,k,t*t*b*u/(1-(b-1)*u))
