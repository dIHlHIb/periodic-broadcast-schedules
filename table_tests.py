"""Exact BankTable checks, Python 3.9+ with assertions enabled."""
from math import comb

if not __debug__:
    raise RuntimeError("enable assertions")

assert 2 * 31**32 <= 32**32
tests = 0
for u in range(1, 5):
    P = 2 ** (2*u)
    N = 2**u - 1
    assert N*u*P**2 <= 2**(6*u) < 2**(7*u)
    for k in range(1, u+1):
        D = 2**k
        H = 2*D
        B = 2**(12*k)
        Z = 2**(8*k)
        assert B*31**(384*k) <= 32**(384*k)
        assert (H+1)**D <= 2*H**D
        for w in range(1, P+1):
            q = w//D
            assert (B-1+Z)**w <= 2**(q+1) * B**w
            # Compute exact upper-tail mass at the larger miss probability 1/B.
            first = (7*u+q)//(8*k)+1
            mass = 0
            for m in range(first, w+1):
                mass = mass*(B-1) + comb(w, m)
            assert 2**(7*u) * mass <= B**w
            assert (first-1)*k*D <= w*k+u*D
            if k == u and w == 1:
                assert first == 1
            tests += 1
assert tests == 1252
print("Exact moment, binomial tail and rounding checks:", tests)

u, N, P = 3, 7, 64
# Disjoint good sets of size exactly 2u. Receiver 0 uses the last bank row.
bank = range(64*u)
good = [{j for j in bank if (64*u-1-j)//(2*u) == i} for i in range(N)]
assert all(len(g) == 2*u for g in good)

def make_slot(a):
    rows = [0]*(384*u)
    for i in range(N):
        t = (a-9*i) % P
        delay = 2 if t == 0 else int(t % 16 == 0)
        rows[384*(delay+1)-1-i] = max(good[i])
    assert len(rows) == 384*u and all(x in bank for x in rows)
    return rows

table = [make_slot(a) for a in range(P)]
def misses(i, k, a):
    return int(good[i].isdisjoint(table[a % P][:384*k]))

checked = 0
for i in range(N):
    for k in range(1, u+1):
        trace = [misses(i, k, a) for a in range(P)]
        assert sum(trace) == [4, 1, 0][k-1]
        for a in range(P):
            M = 0
            for w in range(P+1):
                if w:
                    M += trace[(a+w-1) % P]
                assert 8*k*M <= 7*u + w//(2**k)
                assert M*k*2**k <= w*k + u*2**k
                checked += 1
assert checked == 87360
print("All prefixes, starts and lengths including zero:", checked)

# Remove the only terminal hit, exactly at the end of the last chunk.
assert not misses(0, u, 0)
table[0][-1] = 0
assert misses(0, u, 0)
table[0] = make_slot(0)
# A second variant passes all nonwrapping (2) tests for i=0,k=1.
for a in range(P):
    table[a][383] = 0 if a < 4 or a >= P-4 else max(good[0])
trace = [misses(0, 1, a) for a in range(P)]
assert all(2*sum(trace[a:b]) <= b-a+2*u for a in range(P) for b in range(a, P+1))
assert 2*sum(misses(0, 1, a) for a in range(P-4, P+4)) > 8+2*u
print("Detected missing final hit and a wrap-only violation of (2).")
