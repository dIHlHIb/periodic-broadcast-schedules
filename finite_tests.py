"""Independent finite tests. Python 3.10+, stdlib only. AI-generated, no human review."""
from collections import Counter
from itertools import product
import sys

def bits(x):
    return bin(x).count("1")

def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit

def ranks(family):
    """For each actual receiver, best depth if it is played first."""
    prior = {}
    for s in sorted(set(family) - {0}, key=bits):
        left = s
        # For each index in s take the best earlier continuation excluding it.
        # A depth is attained once the viable children have empty intersection.
        by_depth = {}
        for t, depth in prior.items():
            if t & s == t:
                by_depth[depth] = by_depth.get(depth, s) & t
        prior[s] = 1
        for k in sorted(by_depth, reverse=True):
            left &= by_depth[k]
            if left == 0:
                prior[s] = k+1
                break
    return prior

def graft(m, f, n, g):
    masks = [(1 << n)-1 << (n*i) for i in range(m)]
    outer = [sum(masks[i] for i in range(m) if (r >> i) & 1) for r in f]
    return outer + [t << (n*i) for i in range(m) for t in g]

def nesting():
    assert max(ranks([3]).values()) == 1   # omitting both idle options
    assert max(ranks([1,2,3]).values()) == 2
    assert max(ranks(graft(2,range(4),2,range(4))).values()) == 3  # not 4
    f = graft(8,range(256),8,range(256))
    depths = ranks(f)
    assert (len(f),len(depths),max(depths.values())) == (2304,2287,15)
    print("64 packets: 2304 options, 2287 distinct receivers, depth 15. Two negative controls passed.")

def classes(W,r):
    groups = {}
    for bit in positions(W):
        x = bit.bit_length()-1
        groups[x & ~r] = groups.get(x & ~r,0) | bit
    return groups.values()

def fibers():
    # W is a sublist of distinct input words on three packets.
    R = range(1,8)
    depth = [max(ranks([r for r in R if f & (1<<(r-1))]).values(),default=0)
             for f in range(128)]
    ones = {b:sum(1<<x for x in range(8) if x&b) for b in (1,2,4)}
    supports = [[None]*8 for _ in range(256)]
    for V,r in product(range(1,256),R):
        supports[V][r] = max(max(bits(V&m),bits(V&~m)) for b,m in ones.items() if r & b)
    exact = strong = change = 0
    for W in range(1,256):
        good = biased = static = 0
        for r in R:
            flag = 1<<(r-1)
            parts = list(classes(W,r))
            if all(supports[v][r]==bits(v) for v in parts):
                good |= flag
            if any(all(v&m in (0,v) for v in parts) for b,m in ones.items() if r&b):
                static |= flag
            ok = True
            for v in parts:
                t = v
                while t:
                    if 8*supports[t][r]<5*bits(t):
                        ok = False
                        break
                    t = (t-1)&v
            if ok:
                biased |= flag
        assert static & ~good == good & ~biased == 0
        for f,h in enumerate(depth):
            if not f & ~good:
                assert bits(W)*2**h <= 8
                exact += 1
                change += bool(f & ~static)
            if not f & ~biased:
                assert bits(W)*5**h <= 8*4**h
                strong += 1
    assert (exact,change,strong) == (4053,24,4125)
    print("128 families x 255 nonempty word subsets. Exact",exact,
          "including adaptive-only",change,"and satisfying the robust retention test",strong)

def rotate(x,t):
    return ((x<<t)|(x>>(8-t)))&255

def serve(mask,r):
    return bits(mask&r)==1

def witness():
    order = (1,12,82,2,32,4,16,128)
    slots = [[rotate(mask,t) for mask in order] for t in range(8)]
    counts = {}
    for k in range(1,9):
        counts[k] = Counter()
        for r in range(1,256):
            succeeds = [any(serve(y,r) for y in row[:k]) for row in slots]
            counts[k][sum(succeeds)] += 1
            if k in (3,5,8):
                assert all(sum((succeeds+succeeds)[i:i+8]) >= {3:6,5:7,8:8}[k] for i in range(8))
    print("Worst hits over every eight-slot window for prefixes 1..8:",[min(v) for v in counts.values()])
    print("3-row hit histogram",dict(sorted(counts[3].items())))
    assert [min(v) for v in counts.values()] == [1,3,6,6,7,7,7,8]
    assert counts[3] == {6:116, 7:80, 8:59}
    # Arbitrary nonconsecutive slots need not work. Bit 5 is absent in phase zero.
    assert all(not any(serve(y,1<<5) for y in slots[t%8][:3]) for t in range(0,64,8))
    # Deliberately remove the singleton from the first three rows.
    damaged = [row[1:3] for row in slots]
    assert sum(any(serve(y,255) for y in row) for row in damaged) < 6
    # Every mask at this prefix is data independent. Detect the loss of the singleton.
    assert not any(serve(y,255) for y in order[1:3])
    sets = [x for x in range(256) if bits(x) in (2,6)]
    hits = [sum(1<<i for i,r in enumerate(sets) if serve(y,r)) for y in range(256)]
    best = max(bits(hits[x]|hits[y]|hits[x^y]) for x,y in product(range(256),repeat=2))
    assert len(sets)==56 and best==40 and 8*best < 6*len(sets)
    print("65536 ordered row pairs, joint exact recovery for at most",best,"of 56. Need 42 on average.")
    # A normalized block can pass and still fail across the boundary.
    fail = [0]*6+[1,1,1,1]+[0]*6
    assert sum(fail[:8]) == sum(fail[8:]) == 2 and sum(fail[4:12]) == 4
    print("Boundary mutation rejected: 2 failures per aligned block, 4 across the join.")

def arithmetic():
    def ceil_log(n):
        return (n-1).bit_length()
    # A single 384-row chunk cannot be assumed to contain a bank of 64u rows.
    assert 64*7>384
    assert (15**16)*2 < 16**16 and (31**384)*(2**12) <= 32**384
    for u in range(1,257):
        # Joint union estimate with the separate terminal tests.
        assert 2**(6*u)*2**(3*u)+2**(3*u) < 2**(12*u)
    tests = 0
    proper = 0
    for us in ((1,), (1,2,3,5), (4,4,4), (1,3,12,27), (64,)):
        U,L=sum(us),max(us)
        fns=[sum(min(v,t) for v in us) for t in range(L+1)]
        for R in range(1,161):
            for b in range(R//4+1):
                E=min(L,max(1,ceil_log((R+b)//(b+1))))
                T=1<<ceil_log(min(U,fns[E]+(U+b)//(b+1)))
                f=max(i for i,n in enumerate(fns) if n<=T)
                ks=[min(u,4*min(u,f)+4*u*T//U) for u in us]
                assert sum(ks)<=8*T
                for k,u in zip(ks,us):
                    if k<u:
                        proper += 1
                        assert k >= E+3 and k*(b+1)>=4*u
                        assert 2*R*k+(1<<k)*u < (b+1)*k*(1<<k)
                tests+=1
    assert proper > 0
    assert (tests,proper) == (16600,46)
    print("Budget tests", tests, "proper class prefixes", proper)
    # Check integer budget reduction and the packet cap even around powers of two.
    cases=0
    for d in [1,2,3,6,7,8,9,31,32,33,127,128,129,1023,1024,1025,10**6]:
        for t in range(d.bit_length(),max(100,d.bit_length()+2)):
            p=min(d,t)
            z=(d//p).bit_length()
            A=sum(min(t,2**i) for i in range(d.bit_length()))
            assert z<=p and A<=3*p*z
            if p>=2:
                a=max(1,z//2)
                c=p//(2*a)
                assert 2*c*a<=p and c*2**a<=d and 36*c*a*a>=A
            cases+=1
    print("Packet-budget estimates:",cases,"and terminal-test weights through u=256")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    jobs = {"nesting":nesting,"fibers":fibers,"witness":witness,"arithmetic":arithmetic}
    for key in (sys.argv[1:] or list(jobs)):
        jobs[key]()
