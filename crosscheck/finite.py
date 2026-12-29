"""Independent exact checks, standard library. Run python3 finite.py."""
from collections import Counter
from itertools import combinations, product

def witness():
    # Relabel receiver backwards, count rows directly. Also verify outputs
    # for each isolated support on all words by precomputing the truth table.
    rows = (1,12,82,2,32,4,16,128)
    parity = [v.bit_count() % 2 for v in range(256)]
    hits = []
    for missing in range(1,256):
        first = []
        for _ in range(8):
            i = next(i for i,v in enumerate(rows) if (v & missing).bit_count()==1)
            first.append(i)
            missing = (missing >> 1) | ((missing&1)<<7)
        hits.append([sum(i<k for i in first) for k in range(1,9)])
    print('minima',list(map(min,zip(*hits))))
    print('3-row histogram',Counter(v[2] for v in hits))
    assert list(map(min,zip(*hits)))==[1,3,6,6,7,7,7,8]
    for v in rows:
        for j in range(8):
            if (v>>j)&1:
                for x in range(256):
                    assert parity[v&x]^parity[(v^(1<<j))&x] == (x>>j)&1

def graph():
    # For any 2-bit sender, compare outputs on the 8 singleton words.
    maxpairs = max(sum(a!=b for a,b in combinations(c,2))
                   for c in product(range(4),repeat=8))
    # All-missing served: take a fiber with >=64 words, constant at j.
    # On the remaining 7 coordinates a served triangle would forbid
    # all 6 pairs in each of 32 disjoint translates of a 4-word subspace.
    tri = (3,5,6)
    cosets = {tuple(sorted([w]+[w^e for e in tri])) for w in range(128)}
    assert len(cosets)==32 and sum(map(len,cosets))==128
    assert all(len(set(Q))==4 and all((a^b) in tri for a,b in combinations(Q,2))
               for Q in cosets)
    # For each labeled triangle-free graph, add one vertex with
    # arbitrary independent neighborhood. Count each graph once.
    def graphs(adj=(),size=0):
        n=len(adj)
        if n==7:
            yield size
            return
        for s in range(1<<n):
            if not any(s & a and (s>>i)&1 for i,a in enumerate(adj)):
                new=tuple(a|(((s>>i)&1)<<n) for i,a in enumerate(adj))
                yield from graphs(new+(s,), size+s.bit_count())
    counts=Counter(graphs())
    bound=max(counts)+7
    cap=max(t*bound+(8-t)*maxpairs for t in range(6,9))
    print('triangle-free',sum(counts.values()),'max edges',max(counts),
          'slot bounds',maxpairs,bound,'possible',cap,'required',28*6)
    assert (sum(counts.values()), max(counts), maxpairs, bound, cap) == (133501,12,24,19,162)
    assert cap<28*6

def two_linear():
    # Count compatible receivers by column multiplicity. A coloop must be
    # nonzero and unique, with at most one other distinct nonzero vector.
    req=[r for r in range(256) if r.bit_count() in (2,6)]
    from math import comb
    hist=Counter()
    for a in range(9):
        for b in range(9-a):
            for c in range(9-a-b):
                z=8-a-b-c
                choices=comb(8,a)*comb(8-a,b)*comb(8-a-b,c)
                cols=[0]*z+[1]*a+[2]*b+[3]*c
                def served(r):
                    cnt=Counter(j for i,j in enumerate(cols) if (r>>i)&1 and j)
                    return len(cnt)<=2 and 1 in cnt.values()
                hist[sum(map(served,req))]+=choices
    print('2 linear',sum(hist.values()),max(hist),hist[max(hist)])
    assert sum(hist.values())==65536 and max(hist)==40 and hist[40]==5796
if __name__=='__main__':
    witness()
    graph()
    two_linear()
