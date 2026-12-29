"""Small exact witnesses for the integer proof. Python 3.10+, no dependencies."""
from collections import Counter


def weight(v):
    return bin(v).count("1")


def bank(m, s, sets, u):
    """Conditional expectation for Bernoulli(1/(4s)) masks, using only integers."""
    assert len(sets) < 2**u and u >= 1
    assert all(s <= weight(x) < 2*s and 0 < x < 2**m for x in sets)
    base = 4*s
    den = base**m
    rows = 64*u

    def mean(x, mask, left):
        fixed = weight(x & mask)
        r = weight(x & left)
        if fixed == 1:
            one = (base-1)**r
        elif fixed == 0 and r:
            one = r * (base-1)**(r-1)
        else:
            one = 0
        return 2*den - one * base**(m-r)

    full = (1 << m) - 1
    means = [mean(x, 0, full) for x in sets]
    assert all(8*z <= 15*den for z in means)
    prior = sum(z**rows for z in means)
    assert prior < 2**(62*u) * den**rows
    misses = [0]*len(sets)
    result = []
    for r in range(rows):
        rest = [(z**(rows-r-1)) << f for z, f in zip(means, misses)]
        # In this row the common denominator is den, ignoring completed rows.
        mask = 0
        left = full
        for i in range(m):
            left ^= 1 << i
            def score(v):
                return sum(w*mean(x, v, left) for w, x in zip(rest, sets))
            a = score(mask)
            b = score(mask | (1 << i))
            assert (base-1)*a + b == base*prior
            if b < a:
                mask |= 1 << i
            prior = min(a, b)
        result.append(mask)
        misses = [f + (weight(mask & x) != 1) for f, x in zip(misses, sets)]
        assert prior % den == 0
        prior //= den
    assert prior == sum(1 << f for f in misses)
    assert prior < 2**(62*u)
    assert len(result) == rows
    for x in sets:
        assert sum(weight(y & x) == 1 for y in result) >= 2*u
    return result


def test_banks():
    # Includes all projected sets, a singleton, a duplicate test and an empty class.
    cases = [(6, s, [x for x in range(1, 64) if s <= weight(x) < 2*s])
             for s in (1, 2, 4)]
    cases += [(1, 1, [1]), (3, 2, [3, 5, 6, 7, 7]), (1, 1, [])]
    checked = rows = 0
    for m, s, sets in cases:
        u = max(1, len(sets).bit_length())
        masks = bank(m, s, sets, u)
        rows += len(masks)
        for x in sets:
            for y in set(masks):
                if weight(x & y) == 1:
                    for word in range(2**m):
                        msg = weight(y & word) % 2
                        known = weight(y & word & ~x) % 2
                        assert msg ^ known == int(bool(x & y & word))
                        checked += 1
    assert (len(cases), rows, checked) == (6, 1216, 28162)
    print("Generated", len(cases), "banks with", rows, "rows. XOR checks", checked)


def test_stages():
    """Whole-stage variant in Allocation.lean. Include cases larger than one period."""
    stats = Counter()
    sizes = [(1, 1), (2, 3), (7, 8), (9, 7), (255, 255), (256, 257),
             (127, 2**63), (129, 2**65-1), (1025, 2**96+7), (2**32+1, 2**28)]
    for m, n in sizes:
        d, L = min(m, n), n.bit_length()
        D = d.bit_length()
        units = [min(L, (2*(D-i)+4)*2**i) for i in range(D)]
        A = [sum(min(2**i, t) for i in range(D)) for t in range(L+1)]
        assert all(sum(min(u, t) for u in units) <= 32*A[t] for t in range(L+1))
        stages = []
        total = 0
        for j in range(A[L].bit_length()+1):
            T = 2**j
            f = max(t for t in range(L+1) if A[t] <= T)
            q = (A[L]+T-1)//T
            ks = [min(u, 4*min(u, f)+4*u//q) for u in units]
            assert sum(ks) <= 256*T
            total += 384*sum(ks)
            stages.append((T, f, q, ks, total))
        assert total <= 393216*A[L]
        for R in sorted(set(range(1, 161)) | {2**j+a for j in (9, 19, 67, 201)
                                              for a in (-1, 0, 1)}):
            budgets = set(range(R//4+1)) if R < 200 else {
                0, 1, R//4, R//4-1, R//7, R//17, R//31, R//126}
            for b in budgets:
                E = min(L, max(1, ((R-1)//(b+1)).bit_length()))
                T, f, q, ks, K = next(z for z in stages if A[E] <= z[0]
                                      and A[L] <= (b+1)*z[0])
                assert E <= f and q <= b+1 and K <= total
                assert (b+1)*K <= 393216*((b+1)*A[E]+A[L])
                stats["budgets"] += 1
                for u, k in zip(units, ks):
                    if k == u:
                        stats["terminal"] += 1
                        continue
                    stats["proper"] += 1
                    stats["long"] += R > 2**(2*u)
                    assert k > 0 and E < L and k >= E+3
                    assert 8*R <= (b+1)*2**k and 4*u <= (b+1)*k
                    assert 2*R*k + u*2**k < (b+1)*k*2**k
                    stats["mutation"] += 4*u > (b+1)*4*f
    assert stats == {"budgets": 34160, "terminal": 232352, "proper": 44344,
                     "long": 559, "mutation": 21528}
    print("Whole stages", dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    test_banks()
    test_stages()
