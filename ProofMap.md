# Guide to the Lean proof

The theorem [`Broadcast.Rates.goal`](Goal.lean) proves [`Broadcast.Rates.Goal`](Rates.lean). This guide follows the integer proof and points out where it differs from the [paper construction](Schedule.md). Unless qualified, Lean names here are in `Broadcast.Rates`. These arguments are AI-generated and have no human review.

The two sides use different constructions. The upper bound has one bank and one periodic table per family. Only its prefix length depends on the budget. The lower bound can select a different family for each budget, before seeing the code size or the code list. This distinction is part of the statement.

Take positive integers m,n,R and an integer b≥0 with 4b≤R. Throughout let d=min(m,n), D=L(d), L=L(n), where L(x)=⌊log₂x⌋+1 for positive x and L(0)=1. Put

    E = min(L, L(⌊(R−1)/(b+1)⌋))
    A(d,t) = ∑_{0≤i<D} min(2^i,t)
    price = (b+1) A(d,E) + A(d,L).

In particular E≥1. Below the cap, R≤(b+1)2^E. For E≥2 we have 2^(E−1)b≤R even at the cap. These are the directions of rounding used by the two proofs. See [`Eupper` and `Elower`](Arithmetic.lean).

To compare with [Schedule](Schedule.md), put q=⌊(R−1)/(b+1)⌋. If q>0, the definition of L gives 2^(L(q)−1)(b+1) < R ≤ 2^L(q)(b+1). If q=0, L(q)=1 supplies the lower cutoff. Thus E agrees with the capped logarithm in the paper and price = (b+1)V. This conversion to real logarithms is a paper argument.

## Building the common table

**Projection and counting.** [`pool`](Project.lean) supplies a list of coordinates. When m≤n keep every coordinate. Otherwise pick one missing coordinate per receiver and retain their union. Either way the list of retained positions has no repeats and length h≤d. Every receiver projects to a nonempty set. Zero all mask entries elsewhere. An isolated projected bit is then isolated for the original receiver.

For i<D let s=2^i and consider projections of size in [s,2s). Reserve

    uᵢ = min(L, (2(D−i)+4)s)

chunks for this class. We need a list of fewer than 2^uᵢ tests covering every projection in the class. If capped by L, the actual list, with repetitions, suffices. Otherwise take all sublists in the class of the retained list. To see the bound put H=2^(D−i) and x=2H. Give a sublist of size v weight x^(h−v). The sum is (x+1)^h. If N tests remain after filtering, N x^h ≤ x^(2s)(x+1)^h. As h≤d<Hs, [`Sampling.growth`](Bounds.lean) gives (x+1)^h ≤ x^h·2^s by grouping in blocks of size H, allowing one final partial block. Thus N≤2^((2(D−i)+3)s), with room for a strict inequality. This counting proof permits an empty class. See [`class_cap`](Subsets.lean) and [`groups`](Project.lean).

**Bank.** For each class independently select each coordinate in a mask with probability 1/(4s). For a fixed projected set of size v, any designated member is selected with no other member selected with probability at least (1−(v−1)/(4s))/(4s). Sum these disjoint events to obtain ≥1/8. The formal count uses independence of one coordinate from a function of the others. In [`Bank.free_quiet`](Isolation.lean) the predicate `quiet` ignores the designated coordinate. [`Bank.disjoint` and `Bank.eighth`](Coverage.lean) give the count.

Assign a success weight 1 and a failure weight 2. The mean is at most 15/8. For 64uᵢ independent masks the product has mean ≤2^(60uᵢ). Fewer than 2uᵢ hits would give weight above 2^(62uᵢ). In [`Bank.few`](Bank.lean) the weaker threshold 2^(61uᵢ) already suffices since there are fewer than 2^uᵢ tests. A union bound gives a bank satisfying all tests in [`Bank.generate`](Bank.lean). Both the number of good positions and the bank length count repetitions.

**Local slots.** Apply [`bankTable`](BankTable.lean) with these same good positions. Its [moment proof](BankTable.md) handles every cyclic start simultaneously. For each receiver take the first 384k draws per slot. The terminal k=uᵢ succeeds everywhere. For a proper prefix, [`Broadcast.Window.guarantee`](Window.lean) uses the thresholds

    0 < k < uᵢ,    8R ≤ (b+1)2^k,    4uᵢ ≤ (b+1)k.

[`make_class`](LocalPlan.lean) transfers the hits to actual masks and lifts period 2^(2uᵢ) to 2^(2L). Every class period divides this common period, which is at most 4n². The statement allows 4(n+1)².

**Summing the sizes.** Let p=min(d,t), r=⌊log₂p⌋ and z=D−r for t≥1. The z scales starting at r contribute at least p/2 each and at most p each to A. Earlier scales together contribute at most p. Thus [`lowerA` and `upperA`](Scales.lean) give

    zp ≤ 2 A(d,t),                 A(d,t) ≤ 2zp.

[`sum_units`](Scales.lean) proves ∑ᵢ min(uᵢ,t) ≤ 32 A(d,t). Indeed the sum below r is at most (2z+8)2^r ≤ 10zp by induction. If t≤d, at most zp remains. If t>d there is just one remaining scale and its cost is at most 6p. At t=L this bounds ∑ᵢ uᵢ, so the concatenated bank length is ≤2048 A(d,L).

**Assembling a prefix.** The following variant allows rows to repeat between stages. This avoids any need to synchronize the order in which different classes grow. For each T=1,2,4,…,2^(L(A(d,L))) choose

* f maximal in [0,L] with A(d,f)≤T,
* q minimal positive with A(d,L)≤qT.

Append a block for every class in a fixed order. Each block consists of its first 384k rows in that slot, with

    k = min(uᵢ, 4 min(uᵢ,f) + ⌊4uᵢ/q⌋).

The first contribution summed over classes is ≤128T, including f=0. The other is ≤4∑ᵢuᵢ/q ≤128T. A stage therefore costs at most 98,304 T rows. Concatenate whole stages, fixing this order for every budget. All slots have the same length. The sum of all T is less than 4A(d,L), so length is at most 393,216 A(d,L).

Stop after the first stage with A(d,E)≤T and A(d,L)≤(b+1)T. Such a stage exists, and (b+1)T≤2 price by the failure of the preceding stage or by T=1. That last stage has f≥E and q≤b+1. If k<uᵢ then E≤f<uᵢ≤L. Consequently k≥4E≥E+3 and k>⌊4uᵢ/q⌋. These imply both local inequalities. The floor loses less than one chunk and cannot spoil the second inequality. The total prefix length K obeys (b+1)K≤393,216 price. A hit in this last stage stays a hit in the entire prefix.

[`target_ok`](Targets.lean), [`allocate` and `stopping`](Allocation.lean) prove the choices and cost. [`batches`](Batch.lean) and [`assembled`](Assemble.lean) prove the list inclusions, lengths and common ordering. Each row is replaced by a fixed occurrence in the bank. Mapping the indices back recovers the rows exactly. [`achieve`](Achieve.lean) transfers the traces to the isolation failure predicate `bad`. There is no division by a count of nonempty classes, even for the empty family.

## Forcing the two costs

**Depth at a prescribed length.** For D≤t≤L, again put p=min(d,t), r=⌊log₂p⌋, z=D−r. Here 1≤z≤p. The width z used in Lean may differ by one from the ratio-based width used in [Schedule.md](Schedule.md). If p=1, use one active receiver of depth one. Otherwise let a=max(1,⌊z/2⌋) and take the largest power of two c≤p/(2a). Then 2ca≤p≤4ca and z≤3a.

[`Lower.block`](Embedding.lean) uses the [nesting construction](Proof.md) at the largest stage with 10·4^i≤a, or its singleton seed for a<10. Each block needs at most 2^a packets and 2^a options including idle and has depth h₀≥a²/1600. Repeated doubling makes c parallel copies. Their options number at most 2^(ca)≤min(n,2^t). If a=1 the packets fit by 2c≤p. Otherwise c≤2^r and a≤z−1, giving c·2^a≤2^(D−1)≤d. Their depth h=c h₀ satisfies zp≤19,200 h. Map the packet list injectively into Fin m, then filter out idles. [`Lower.packet_fit`](Packing.lean) controls the packet count. [`Lower.hard`](Packed.lean) includes the singleton and every intermediate integer size.

**Perfect service term.** Fix a list of R arbitrary K-bit codes passing the repeated-input test. For the first min(R,4b+1) codes every input is reliable at the 5/8 threshold. [`Lower.first_cost`](MenuCost.lean) uses [`Broadcast.robustBits`](Cost.lean) to obtain h≤16(b+1)K, hence K≥1 for these positive depths. Taking t=L yields A(d,L)≤614,400(b+1)K in [`Lower.price_full`](Prices.lean).

**Reliability term.** Take t=max(E,D). Let w=⌊8(t+1)/E⌋+1, k=24w. Then Ek≤408t. Draw k codes independently with replacement. For a fixed input and a receiver write Z for the number of errors. Failure of the 5/8 test implies Z>9w.

* For E<8, w≥t+1. The mean of 2^Z is at most (5/4)^k≤2^(8w), so the failure fraction is ≤2^(−t−1).
* For E≥8, put r'=E−1. Each draw has error fraction at most 2^(−r'). The mean of 2^(r' Z) is at most 2^k. Since 9r'w≥k+t+1, the same tail estimate holds.

Union over at most 2^t receivers for this input, then average over inputs. One list passes on at least half the words. [`Lower.small_tail` and `Lower.large_tail`](MenuTail.lean) and [`Lower.sampled_words`](GoodMenu.lean) do this with integer sums. The retained-input bound gives h≤4(kK+1)≤8kK. Hence Eh≤3264tK by [`Lower.sampled_cost`](MenuCost.lean).

For t=E, A(d,E)≤2zp. For t=D≥E, p=D and 2⌊log₂D⌋≤D, so D²≤2zp and A(d,E)≤DE. Either way t A(d,E)≤2E zp. [`Lower.price_short`](Prices.lean) concludes A(d,E)≤125,337,600 K. Selecting the witness for the larger summand of price and doubling the larger constant gives [`converse : Converse 250675200`](Goal.lean). This same constant suffices for both sides.

## From masks to rates

[`Binary.encode`](Parity.lean) packs the XOR values into a K-bit alphabet. [`Binary.decode`](Decoder.lean) proves recovery since the value at an isolated position is fixed among words consistent with the transcript and the known bits. Its reader has exactly the interface in [Code.lean](Code.lean).

In [Optimal.lean](Optimal.lean), `table_valid` bounds actual errors by isolation failures, and `common_table` applies this to the single table supplied by `achieve`. The lower bound uses `repeated` to plug a constant sequence into the first R slots. Finally `optimum` proves existence of the minimum uniform K over families, with both integer inequalities.

For m≥n, [`A_bounds`](RatePrice.lean) bounds A(n,t) between Lt/4 and Lt for 1≤t≤L. For b=0, `zero_price` puts price between L²/4 and 2L². For b=⌊R/4⌋, E≤2 and R/4≤b+1≤R, giving (RL+L²)/4≤price≤2(RL+L²) in `quarter_price`. The explicit inequalities [`zero_misses` and `quarter_misses`](Regimes.lean) include R=1 and n=1.

**Paper conversion.** For n≥2, log₂ n≤L≤log₂ n+1≤2 log₂ n. Substitution gives Θ(log² n) for b=0. Dividing the quarter-budget inequalities by R gives Θ(log n + log² n/R). The second term is at most a constant times the first when R is at least a constant times log n. For bounded R it has order log² n. No limiting assumption on R is needed.

The Lean selection arguments prove existence by finite lists and classical choice. [Schedule.md](Schedule.md) gives a separate deterministic polynomial construction using actual class sizes and conditional expectations. The formal proof makes no running-time or numerical efficiency claim.

## How long a period is forced?

[`period_necessary`](Period.lean) assumes m≥n≥1 and uses the same hard family at t=L for all P and all approximation factors C. Suppose the table has positive period P and for each admissible R,b some common prefix meets the price bound with factor C and the per-receiver isolation guarantee at all starts. At R=4PL and b=L−1, a miss at any phase repeats 4L times. In particular the selected prefix at phase zero must be perfect for every receiver. Its one-slot code forces L²≤2,457,600 K. In the chosen window E≤L(P)+2, so K≤C L (L(P)+3). Canceling L gives

    L(n) ≤ 2,457,600 C (L(P)+3).

**Paper consequence.** For a fixed positive C, L(P)≤log₂ P+1 gives log₂ P ≥ (log₂ n)/(2,457,600 C) − 4. Thus P≥n^δ for some δ>0 and all sufficiently large n. This statement concerns the isolation test on periodic tables. It imposes no upper limit on bank size or storage.
