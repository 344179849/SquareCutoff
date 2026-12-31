"""Python 3.10+, standard library. Independent finite checks, no Lean imports."""
from itertools import product
from fractions import Fraction
from collections import Counter

def check(ok):
    if not ok:
        raise ValueError("certificate failed")

def constraints(n):
    # Every choice of spectator bits gives one equation per forbidden bra.
    for j in range(n-1):
        for outer in product(range(2), repeat=n-2):
            for f in ((1,0,0,0), (0,0,1,-1)):
                row = [0]*(2**n)
                for b in range(4):
                    word = outer[:j]+divmod(b,2)+outer[j:]
                    k = sum(v<<i for i,v in enumerate(reversed(word)))
                    row[k] = f[b]
                yield row

def rank(rows, binary):
    basis = {}
    for row in rows:
        x = [v%2 if binary else Fraction(v) for v in row]
        for j,a in enumerate(x):
            if not a:
                continue
            if j not in basis:
                basis[j] = x if binary else [b/a for b in x]
                break
            x[:] = [(u^v if binary else u-a*v) for u,v in zip(x,basis[j])]
    return len(basis)

for n,dim in enumerate([2,2,1,0],1):
    rows = list(constraints(n))
    ranks = [rank(rows,b) for b in (False,True)]
    check(ranks == [2**n-dim]*2)
    print("chain",n,"equations",len(rows),"rank Q,F2",ranks,"nullity",dim)
    if n == 3:
        check(all(r[2]+r[3]==0 for r in rows)) # |010> + |011>
# Construct a complete 3 x 3 witness and apply every forbidden bra on each edge.
from pathlib import Path
from math import prod
import re
ket = {bits:prod(((1,0),(0,1),(1,1))[i%3][bit] for i,bit in enumerate(bits))
       for bits in product(range(2),repeat=9)}
check(sum(ket.values()) == 8)
for step,bras in ((1,((1,0,0,0),(0,0,1,-1))),(3,((0,1,-1,0),))):
    for i in range(9-step):
        if step==1 and i%3==2: continue
        j=i+step
        for bits in ket:
            if bits[i] or bits[j]:continue
            part=[ket[bits[:i]+(x,)+bits[i+1:j]+(y,)+bits[j+1:]]
                  for x,y in product(range(2),repeat=2)]
            for bra in bras:check(sum(a*b for a,b in zip(part,bra))==0)
print('3x3 witness checked on 12 edges')
lean=(Path(__file__).resolve().parent/'Lean'/'RankCertificate.lean').read_text(encoding='utf8')
def indices(k):
    return list(map(int,re.search(r'def '+k+r'.*?\[([0-9,]+)\]',lean)[1].split(',')))
R,C=indices('selectRow'),indices('selectCol')
check(len(set(R))==len(R)==16 and sorted(C)==list(range(16)))
matrix=list(constraints(4))
M=[[matrix[i][j] for j in C] for i in R]
check(all(M[i][j]==0 for i in range(16) for j in range(i+1,16)))
det=prod(M[i][i] for i in range(16))
check(abs(det)==1)
print('Lean row/column indices, independent triangular minor det',det)

def edge(m,x,y):
    return m >> (2*x+y) & 1

def feasible(n,h,v):
    rows = [r for r in product(range(2),repeat=n)
            if all(edge(h,x,y) for x,y in zip(r,r[1:]))]
    live = rows
    for _ in range(n-1):
        live = [s for s in rows if any(all(edge(v,x,y) for x,y in zip(r,s)) for r in live)]
    return bool(live)

def repeat(h,v):
    for a,b,c,d in product(range(2),repeat=4):
        if all(edge(h,x,y) and edge(h,y,x) for x,y in ((a,b),(c,d))) and all(
          edge(v,x,y) and edge(v,y,x) for x,y in ((a,c),(b,d))):
            return True
    return False

counts = Counter()
for h,v in product(range(1,16),repeat=2):
    a,b = feasible(2,h,v),feasible(3,h,v)
    check(b == repeat(h,v) and (not b or a))
    counts[a,b] += 1
check(feasible(2,2,9) and not feasible(3,2,9))
print("diagonal (F2,F3)",dict(counts),"total",sum(counts.values()))
print("PASS")
