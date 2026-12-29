# One table for all receivers, offsets and prefixes

This hand argument proves the [table guarantee](Rates.lean#L52) for one bank. The Lean proof of [Broadcast.Rates.bankTable](BankTable.lean#L36) uses the stronger integer inequality (A) from [Sampling.simultaneous](Joint.lean#L53). The argument and checks are AI-generated, without human review.

Let u ≥ 1, 0 ≤ N < 2^u, and let each receiver mark at least 2u of the 64u bank indices as good. Count positions, even when two bank rows coincide. Put P = 2^(2u). In each of the P slots independently draw a list of 384u uniform indices, independently with replacement. Repeat these same lists modulo P.

For receiver i, start a in [0,P), length 1 ≤ w ≤ P and number of chunks 1 ≤ k ≤ u, let M be the number of slots in [a,a+w) in which the **first** 384k entries all miss i. Write D = 2^k. We will obtain one draw satisfying

    8k M ≤ 7u + ⌊w/D⌋                                           (A)

for every such quadruple, including k = u.

## A single test

The chance p of a miss in one slot is bounded by

    p ≤ (31/32)^(384k) ≤ 2^(-12k).

Indeed 2·31^32 ≤ 32^32, and 384k = 32·12k. There are no assumptions on overlap among receivers' good sets. Give a slot weight Z = 2^(8k) for a miss and 1 for a hit. With H = 2D,

    E Z = 1 + p (2^(8k) − 1) ≤ 1 + 2^(-4k) ≤ 1 + 1/H,

since k+1 ≤ 4k. Any two distinct positions among w consecutive slots differ by a nonzero amount of absolute value less than P, so their residues are distinct. The w lists are therefore independent, including when the window wraps. Their weights multiply to 2^(8k M).

For integers 0 ≤ r ≤ D, one has (H+1)^r (H−r) ≤ H^r H. Equality holds at zero. The step from r to r+1 follows by multiplying the inequality (H+1)(H−r−1) ≤ H(H−r) by (H+1)^r and using the previous bound. At r = D, division gives (1+1/H)^D ≤ 2. Set q = ⌊w/D⌋. Since w ≤ D(q+1),

    E 2^(8k M) ≤ (1+1/H)^w ≤ 2^(q+1).

Violation of (A) means 8k M ≥ 7u+q+1 by integrality. Each violating table contributes at least 2^(7u+q+1) to the weight sum. Dividing the expectation bound by this threshold gives probability at most 2^(-7u).

## Simultaneity and the stated conclusion

The number of tests is N u P² ≤ 2^u · 2^u · 2^(4u) = 2^(6u), using u ≤ 2^u. The union bound gives failure probability at most 2^(-u) < 1. Thus a single table passes all tests. The argument includes N = 0 because the draw space is nonempty and the union then is empty. No independence between tests is needed.

At k = u, w = 1, the floor is zero and 8u M ≤ 7u forces M = 0. This is a hit in each full list, extended to every natural slot by periodicity. For 1 ≤ k < u, (A) implies k M ≤ u + ⌊w/D⌋, whence

    M (k·2^k) ≤ u·2^k + w ≤ w k + u·2^k.

This is precisely Window.localBound, including w = 0 by zero misses. Any natural start reduces modulo P. The lists have length 384u and period P by construction. All prefixes used here belong to those very lists.
