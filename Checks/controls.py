"""Review controls, using every simple path in each ordered pair. Python 3."""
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
for t in product((0, 1, 2), repeat=6):
    weights = [prod(3 + a*z[i]*z[j] for (i,j),a in zip(edges,t)) for z in samples]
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

a=F(3,1)/F(32,25)**4
assert 2*a**624 <= 10**11*6**25 < 2*a**625
assert F(8,5)**1646 <= 10**20*4**525 < F(8,5)**1647
print("Integer comparison of the two sufficient selector cutoffs passed")
def idx(i,j):
    return edges.index(tuple(sorted((i,j))))
paths=[(tuple(idx(i,j) for i,j in combinations(s,2)),tuple(idx(i,j) for i,j in zip(s,s[1:])))
       for n in (2,3,4) for s in permutations(nodes,n) if s[0]<s[-1]]
assert len(paths)==30
scale=10**14
count=0
for a in product([(i,j) for i in range(3) for j in range(i,3)],repeat=6):
    low,high=zip(*a)
    den0,g0=states[low]
    den1,g1=states[high]
    D=den0*den1
    lo=[z*den1 for z in g0]
    hi=[z*den0 for z in g1]
    losses=[isqrt((x-y)*scale**2//D) for x,y in zip(hi,lo)]
    for pairs,steps in paths:
        lhs=min(hi[i] for i in pairs)**3-min(lo[i] for i in pairs)**3
        assert lhs*scale**2 <= 3*D**3*sum(losses[i] for i in steps)**2
        count+=1
assert count==1399680
print("Ordered model pair / path controls passed",count)
