"""Fresh-word worst costs on one to three bits, by enumeration of partitions.

Unlabelled partitions of input words are exactly arbitrary encoders up to
relabelling and omission of unused transcripts. Maximum coverage within a
slot is simultaneous because decoders are receiver-specific. Any R-slot
solution repeats cyclically. Dominance pruning never loses a feasible code.
"""
from itertools import combinations_with_replacement
from collections import Counter
def partitions(xs,blocks=()):
    if not xs:
        yield blocks
        return
    x,*rest=xs
    yield from partitions(rest,blocks+((x,),))
    for i,b in enumerate(blocks):
        yield from partitions(rest,blocks[:i]+(b+(x,),)+blocks[i+1:])

def solve(m):
    req=list(range(1,2**m))
    families=range(1,1<<len(req))
    def incidence(block):
        good=0
        for r in req:
            differences={}
            for x in block:
                differences.setdefault(x&~r,[]).append(x)
            for part in differences.values():
                stable=r
                for x in part[1:]:
                    stable &= ~(x^part[0])
                if not stable:
                    break
            else:
                good|=1<<(r-1)
        return good
    masks=[set() for _ in range(m+1)]
    cache={}
    tally=0
    for part in partitions(list(range(2**m))):
        cap=(len(part)-1).bit_length()
        mask=(1<<len(req))-1
        for block in part:
            if block not in cache: cache[block]=incidence(block)
            mask&=cache[block]
        masks[cap].add(mask)
        tally+=1
    for k in range(1,m+1):
        masks[k]|=masks[k-1]
    masks=[sorted(a for a in level if not any(a!=b and a&b==a for b in level)) for level in masks]
    print('m',m,'partitions',tally,'maximal masks per K',list(map(len,masks)))
    assert tally==[0,2,15,4140][m]
    for R,b in ((1,0),(4,1),(8,2)):
        cost={}
        for k,options in enumerate(masks):
            covered=set()
            for slots in combinations_with_replacement(options,R):
                service=0
                for i in range(len(req)):
                    if sum((s>>i)&1 for s in slots)>=R-b: service|=1<<i
                covered.add(service)
            for f in families:
                if f not in cost and any(f&g==f for g in covered): cost[f]=k
        assert min(cost.values())>0 and len(cost)==len(families)
        if m == 3:
            assert Counter(cost.values()) == ({1:59, 2:67, 3:1} if b==0 else {1:59, 2:68})
        worst=[max(cost[f] for f in families if f.bit_count()<=n) for n in req]
        print('   (R,b)',(R,b),'cost histogram',dict(Counter(cost.values())),'worst over ≤n',worst)
for m in (1,2,3): solve(m)
