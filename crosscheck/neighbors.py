"""Two-bit arbitrary-slot certificate using 64 selected input words.
Only integer incidences are used. Check supporting lines at every possible
neighborhood size and the multiplicity bound on actual cube translations.
"""
from itertools import combinations
from math import comb

def cap(d):
    centers=1<<d
    size=64
    q,r=divmod(d*size,centers)
    # Supporting affine lower bound for binom(m,2) on integer m.
    assert all(comb(m,2)>=comb(q,2)+q*(m-q) for m in range(d+1))
    incidences=centers*comb(q,2)+q*r
    for i,j in combinations(range(d),2):
        # For a fixed pair, w maps to the first endpoint in the selected
        # class injectively. The endpoints differ only on that pair.
        endpoints={(w^(1<<i),w^(1<<j)) for w in range(centers)}
        assert len({x for x,y in endpoints})==centers
        assert all(x^y==(1<<i)|(1<<j) for x,y in endpoints)
    forbidden=(incidences+size-1)//size
    print('dimension, incidences, forbidden pairs, maximum served',d,incidences,forbidden,28-forbidden)
    return 28-forbidden
normal=cap(8)
all_missing=cap(7)
bound=max(t*all_missing+(8-t)*normal for t in (6,7,8))
assert bound==162<6*28
