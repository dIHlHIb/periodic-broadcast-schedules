"""Exact checks of the active-set game and of retention in one broadcast fiber."""
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

def depth(ms):
    # For each possible opening, each bit has its own best continuation.
    vals={}
    for m in sorted(set(ms)-{0},key=int.bit_count):
        avoid={1<<j:0 for j in range(m.bit_length()) if (m>>j)&1}
        for child,d in vals.items():
            if child & ~m: continue
            for x in avoid:
                if not child & x and d>avoid[x]: avoid[x]=d
        vals[m]=1+min(avoid.values())
    return vals

def stages():
    for c in (2,4,8):
        blocks=[((1<<c)-1) << (i*c) for i in range(c)]
        options=[sum(sel) for size in range(c+1) for sel in combinations(blocks,size)]
        options.extend(s<<(i*c) for i in range(c) for s in range(1<<c))
        d=depth(options)
        print('square side',c,'options, distinct, depth',len(options),len(d),max(d.values()))
        assert len(d)==(1+c)*((1<<c)-1)-c
        assert max(d.values())==2*c-1

def cube():
    # Compute exact solvability, a fixed-index variant, and the 5/8
    # condition by explicitly rejecting every offending subset.
    inputs=range(8)
    @lru_cache(None)
    def popular(r,T):
        return max(sum((x&b)==v for x in T)
                   for b in (1,2,4) if b&r for v in (0,b))
    levels={f:max(depth(f).values(),default=0)
            for s in range(8) for f in combinations(range(1,8),s)}
    exact=adaptive=retain=0
    for size in range(1,9):
        for W in combinations(inputs,size):
            possible,static,good=set(),set(),set()
            for r in range(1,8):
                pairs=[x^y for x,y in combinations(W,2) if not (x^y)&~r]
                if any(r&b and all(not z&b for z in pairs) for b in (1,2,4)):static.add(r)
                tests=[T for s in range(2,size+1) for T in combinations(W,s)
                       if all(not (T[0]^x)&~r for x in T)]
                if all(popular(r,T)==len(T) for T in tests): possible.add(r)
                if all(8*popular(r,T)>=5*len(T) for T in tests): good.add(r)
            assert static<=possible<=good
            for f,h in levels.items():
                if possible.issuperset(f):
                    exact+=1
                    adaptive+=not static.issuperset(f)
                    assert size*(1<<h)<=8
                if good.issuperset(f):
                    retain+=1
                    assert size*5**h <= 8*4**h
    print('depth distribution',Counter(levels.values()))
    print('exact, adaptive only, retain',exact,adaptive,retain)
    assert (exact,adaptive,retain)==(4053,24,4125)

stages()
cube()
