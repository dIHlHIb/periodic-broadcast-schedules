"""Enumerate all unordered pairs of extra masks for a singleton fixed at zero.
Histogram is computed by union of translated events. No supplied triple is needed.
"""
from itertools import combinations
def rot(x):
    return (x>>1)+((x&1)<<7)
def orbit(x):
    for i in range(8):
        yield x
        x=rot(x)
rr=[list(orbit(x)) for x in range(1,256) if min(orbit(x))==x]
suc={m:[sum(1<<i for i,x in enumerate(O) if (x&m).bit_count()==1)
        for O in rr] for m in range(1,256)}
def least(b,c):
    return min((i|j|k).bit_count() for i,j,k in zip(suc[1],suc[b],suc[c]))
works=[(1,b,c) for b,c in combinations(range(2,256),2) if least(b,c)>=6]
print('orbits, successful triples, first triple',len(rr),len(works),works[0])
print('best minimum',max(least(b,c) for _,b,c in works))
print('contains published masks', (1,12,82) in works)
assert len(rr)==35 and len(works)==32 and (1,12,82) in works
