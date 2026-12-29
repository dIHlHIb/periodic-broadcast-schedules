# How many bits buy a reliable broadcast of any missing packet?

This paper gives a proof and a deterministic construction. Lean proves the general integer theorem [`Broadcast.Rates.goal`](Goal.lean) and the optimum bounds [`Broadcast.Rates.optimum`](Optimal.lean). The [proof guide](ProofMap.md) describes the variants used in Lean. The polynomial-time analysis below is a paper argument. See [verification scope](VERIFICATION.md) and [prior work](Literature.md).

AI generated the mathematics, exposition and software. No human has reviewed them.

## Service guarantee

A sender holds m bits. Up to n receivers each lack some nonempty subset of the bits and know all the others. The sender knows these sets. A receiver wants the index and value of **any one** missing bit. It may choose the index after seeing its observation. Fix positive m and n. A slot is one complete broadcast for one input word. For example, if a receiver lacks positions 1 and 3, the XOR of positions 1 and 2 reveals bit 1 by cancellation. The XOR of 1 and 3 alone leaves both unknown.

A slot has a publicly known number. It carries at most K bits in fixed positions, equivalently at most 2^K possible strings, with no free timing channel. Encode and decode each slot separately. Every word is allowed in every slot. There is no feedback, extra randomness, or decoding across slots. The missing sets stay fixed, as in repeated independent blocks with a common distribution of side information. Neither word values nor the slot number need be random.

Fix an integer R ≥ 1 and 0 ≤ b ≤ R/4 integral. For **every sequence of input words, every receiver and every R consecutive slots**, at most b outputs may be wrong. A wrong index, a wrong value or a missing output counts as an error. Lean uses total decoders. Replacing an abstention by an arbitrary pair can only reduce errors, so a lower bound for total decoders covers abstentions as well. This requirement is weaker than requiring all receivers to succeed together in all but b slots. For a single window and a repeated word it implies error probability at most b/R per receiver when one of its slots is chosen uniformly. The converse below needs only this last, weaker property. The schedule in the upper bound works for every sequence of fresh inputs.

Requiring the guarantee only on repeated words is strictly weaker than requiring it on every input sequence. Consider two bits and a receiver missing only the second. Repeat four slots periodically, assigning a different exceptional two-bit word to each slot of the period. Transmit the second bit, inverted exactly on the exceptional word, and have the receiver report the transmitted value. Each repeated word causes one failure. A sequence of the four exceptional words causes four. Thus a converse that needs only the repeated-word test also rules out schemes which exploit input-dependent failures.

Let K\* be the maximum over families of at most n missing sets of the minimum such K. For this minimum even an arbitrary deterministic nonlinear code chosen separately for each slot, with R and b known, is allowed.

## Result

Use binary logarithms. Define

    d = min(m,n)                    L = ceil(log₂(n+1))
    E = min(L, max(1, ceil(log₂(R/(b+1)))))
    A(d,t) = sum over s = 1,2,4,... ≤ d of min(s,t)
    V = A(d,E) + A(d,L)/(b+1).

**Claim.** K\* is between two positive absolute constants times V. For each family one can prepare a bank of O(A(d,L)) XORs and one periodic table of ordered row indices, **before R and b are specified**. Its period is at most 4(n+1)². For each R,b a common prefix of length O(V) in every slot suffices. Construction is deterministic in polynomial time in the explicit instance size. The claim is about communication order. It gives no attractive numerical constants or speed guarantee for the construction.

For m ≥ n and n ≥ 2 this is Θ(L E + L²/(b+1)) by [`Broadcast.Rates.A_bounds`](RatePrice.lean). With no misses it is Θ(L²). At b=⌊R/4⌋ it is Θ(L+L²/R). See the [integer bounds](Regimes.lean) and [logarithm comparison](ProofMap.md#from-masks-to-rates). Thus allowing a constant fraction of misses does not suffice to get logarithmic cost in bounded windows. Windows of order log n do suffice. At small m one must cap the cost. With m=1 the worst-case cost is exactly one bit. Send it in every slot. The zero-bit averaging argument below rules out less.

## Lower bound

The Lean proof of [`Broadcast.Rates.converse`](Goal.lean) follows these steps with different rounding and constants. In particular, [`Broadcast.Rates.Lower.hard`](Packed.lean) rounds the number of parallel copies down to a power of two, and [`Broadcast.Rates.Lower.sampled_words`](GoodMenu.lean) takes the sample size to be a multiple of 24.

### A family for a prescribed number of packets

For every integer ceil(log₂(d+1)) ≤ t ≤ L, there is a family on at most d packets with at most n actual receivers, at most 2^t actual receivers, and depth h ≥ A(d,t)/57600 in the sense of [Proof.md](Proof.md). Unused packets can be fixed, and become known to everyone. Duplicate receivers do not matter.

Set p=min(d,t), z=1+⌊log₂(d/p)⌋. Then z ≤ p. If p=d then z=1. Otherwise p=t and d<2^t implies z≤t. For dyadic s ≤ p the sum of s is at most 2p. Above p at most z powers occur, so A(d,t) ≤ 3pz (when p=d there are none).

If p=1 here then d=1 and one receiver works. Otherwise take

    a = max(1, floor(z/2)),         c = floor(p/(2a)).

Thus a ≤ p/2, a ≥ z/3 and c ≥ p/(4a). Use c disjoint parallel copies of a block. For a ≥ 10, [the construction](Proof.md) with option budget 2^a has at most 2^a packets, at most 2^a options **including idle**, and depth ≥ a²/1600. For a < 10 use one packet with its two options. The combined length is at most 2^(ca) ≤ 2^(p/2) ≤ n (since p≥2 and n≥2^(L−1)). The packet count is at most c·2^a ≤ p·2^(z−1) ≤ d. Depth is at least ca²/1600 ≥ pz/19200. This proves the stated bound in the range used.

### A counting lemma with unflagged errors

Take a nonempty list of k codes, each sending K bits. For a set W of distinct binary inputs suppose **each** receiver on **each** input in W gets at least 5k/8 correct answers from the list. The correct answers may involve different indices. For m₀ packets and depth h,

    |W| · 5^h ≤ 2^(kK) · 2^m₀ · 4^h.                         (1)

Fix the joint transcript. For inputs agreeing outside an active region S of depth h, their count is at most 2^|S| (4/5)^h. This holds at depth zero. Otherwise choose a first receiver U inside S and partition by values in S outside U. In a nonempty part every code in the list makes its own fixed prediction. Averaging over entries, one prediction is correct on at least 5/8 of the part. Keep these inputs. This fixes one bit indexed in U, leaving depth h−1 inside U minus that bit. Hence the part has size at most (8/5)·2^(|U|−1)(4/5)^(h−1). Multiply by at most 2^(|S|−|U|) parts and sum over at most 2^(kK) transcripts. The retained entry may depend on the part. This is a counting argument and requires no way for a receiver to identify the good entry.

If |W| ≥ 2^(m₀−s), then h ≤ 4(kK+s), since (5/4)^4 > 2. See [`Broadcast.robust`](Menu.lean) and [`Broadcast.robustBits`](Cost.lean). Under the service requirement K ≥ 1 for any nonempty family. With zero transmitted bits a prediction has success probability at most 1/2 on uniform words even if its index depends on the known values. Averaging over slots contradicts the required 3/4 success.

### Two costs

First take the family at t=L. On a repeated word the first k=min(R,4b+1) slots contain at most b wrong answers per receiver. The success fraction is at least 3/4. Apply (1) with s=0. This gives K ≥ A(d,L)/(16·57600·(b+1)). For n≥1024 and 2^(B−1)<n, [`Broadcast.finiteMenu`](Cost.lean) gives a separate bound B² < 6400 K min(R,4b+1) with at most n packets.

For the second cost use t=max(E,ceil(log₂(d+1))) ≤ L and its family. Sample k=ceil(192(t+1)/E) slots independently with replacement in one window. Fix a receiver and a repeated word. A draw errs with probability at most min(1/4,2^(1−E)). If E≥8 the probability of more than 3k/8 errors is at most

    2^k · 2^((1−E)3k/8) ≤ 2^(−Ek/8)

by union over subsets of draw positions. If E<8, writing Z for the error count, the mean of 2^Z is at most (5/4)^k < 2^(k/3). Markov gives a tail below 2^(−k/24). Either way the tail is at most 2^(−Ek/192) ≤ 2^(−t−1). Union over at most 2^t receivers, then average over the words. One fixed list works at threshold 5/8 for at least half of all words. No union over all words was made. With s=1, (1) gives h ≤ 4(kK+1) ≤ 8kK since K≥1, and k ≤ 385t/E.

If t=E this directly gives K = Ω(A(d,E)). Otherwise t=ceil(log₂(d+1)), so d≥t, 2^(t−1)≤d<2^t, and z≥t/4. For the last inequality check t=1,2,3 separately and use log₂ t ≤ t/2 for t≥4. Thus h≥t²/76800, while A(d,E)≤Et. Again K = Ω(A(d,E)). Taking the maximum of the two lower bounds suffices. **The two worst families need not coincide.**

## Upper bound

This paper construction uses actual class sizes, a selection probability of 1/(2s) and incremental prefixes. [`Broadcast.Rates.achieve`](Achieve.lean) uses upper bounds on class sizes, probability 1/(4s) and whole stages. Both give one table before the budget is chosen.

Retain one designated missing position per receiver and take the union of the retained positions. This keeps at most d bits and leaves every projected unknown set nonempty. Send combinations of these bits only. Group distinct projected sets by the dyadic s with s ≤ size < 2s. Skip empty classes. For one class with N sets write u=ceil(log₂(N+1)).

### A common bank of XORs

Sample each bit independently with probability 1/(2s) in one XOR. A set of size v in the class sees exactly one missing bit with probability

    (v/(2s)) (1−1/(2s))^(v−1) ≥ 1/8.

Here (1−1/x)^x ≥ 1/4 for x≥2, by monotonicity. A single hit reveals the index from the support and the value by cancelling known terms. For 64u independent rows let H count hits at one set. The expectation of 2^(−H) is at most (15/16)^(64u) < 2^(−4u), since (15/16)^16 < 1/2. Hence Pr[H<2u] < 2^(−2u). By union there exists a bank giving **at least 2u** hits per set. Equivalently the potential summing 2^(2u−H) over sets has expectation below one. Fix the row bits one at a time to keep its conditional expectation from increasing.

### One cyclic table for the class

This section uses a binomial tail. The [moment argument](BankTable.md) proves the single-class existence statement in [`Broadcast.Rates.bankTable`](BankTable.lean). The conditional expectations below give the paper algorithm.

Put P=2^(2u). In each of P slots take 384u independent draws with replacement from the bank. Divide them into u chunks of 384 positions each. At every prefix of k chunks, 1≤k≤u, a given set misses with probability at most (31/32)^(384k) ≤ 2^(−12k). Slots are independent before repetition.

Require a hit at k=u for every set in every slot. There are at most NP ≤ 2^(3u) such tests, so the expected number of terminal misses is at most 2^(−9u). No single chunk needs to hold the bank.

For every set, every 1≤k<u, and every cyclic window of 1 ≤ w ≤ P slots require

    misses ≤ w·2^(−k) + u/k.                                    (2)

For a fixed test let j be the smallest integer strictly above its right hand side. The probability of violation is zero for j>w. Otherwise it is at most

    binom(w,j) 2^(−12kj) ≤ (e w/j)^j 2^(−12kj)
                          ≤ 2^(−9kj) < 2^(−9u).

The w slots are distinct even across the wrap. There are at most N u P² ≤ 2^(6u) proper-prefix tests. Together with the separate terminal tests the expected number of violations is at most 2^(−3u)+2^(−9u) < 1. Fix the draws one at a time, always choosing a row that does not increase that conditional expectation.

The two conditional expectation procedures are polynomial. In the first, the unfinished support of a set in a row needs exactly zero or one additional hits, or success is already impossible. Its probability follows from the binomial formula. Multiply the row expectations. In the second, a slot's conditional miss probability is zero after a fixed hit, and otherwise a power of the bad fraction of the bank. Use that probability directly for a terminal test. For a cyclic test multiply the w polynomials (1−p)+pX with these probabilities p, and sum coefficients from j onwards. All probabilities are rational. A common denominator divides the product of the denominators of the remaining independent choices. Its bit length is polynomial. So are the number of tests and the bit length of their summed numerator, since P≤4N² for each nonempty class. Each choice has at most 64u alternatives. This direct method can be expensive.

Now repeat the table. See also [`Broadcast.Window.extend`, `guarantee` and `terminal`](Window.lean). For **any** R write it as complete periods and a remainder. Apply (2) separately. Since (u/k)/P ≤ 2^(−k) for k≤u,

    misses ≤ R·2^(−k) + (R/P+1)u/k ≤ 2R·2^(−k) + u/k.            (3)

If k=u use the terminal guarantee instead. Thus it suffices to use k=u or both k≥E+3 and k≥4u/(b+1) when E is uncapped. In the latter case (3) is at most (b+1)/2 < b+1. When E=L the schedule will send all u chunks.

### A common prefix for all classes

If there are no receivers, send nothing. Otherwise write S(t)=Σ min(u,t) over classes and U=Σu=S(L). For 1≤t≤L,

    S(t) = O(A(d,t)).                                           (4)

Indeed a class with scale s≤d has u≤C s(1+log₂(d/s)) for an absolute C. For 2s≤d sum the binomial counts through size 2s, bounded by (ed/(2s))^(2s) by weighting the binomial expansion of (1+2s/d)^d. For 2s>d use 2^d. Now put p=min(d,t). At scales above p each contribution is at most t and is counted in A. At smaller scales sum Cs(1+log₂(d/s)) geometrically, obtaining O(p(1+log₂(d/p))). This is O(A) since the largest dyadic s≤p contributes at least p/2, and at least floor(log₂(d/p)) dyadic scales exceed p when p<d.

Take the longest class period as the common period. Every shorter one divides it. For T=1,2,4,… ending with the first power at least U, let f be the largest integer in [0,L] with S(f)≤T. In each slot extend each class's prefix to

    k_u(T) = min(u, 4 min(u,f) + floor(4uT/U))

chunks, appending only the new rows in a fixed class order. These targets are nondecreasing. The total number of chunks at T is at most 8T. For service R,b stop at the first T≥min(U,S(E)+U/(b+1)). At T≥U all classes have certain success. Otherwise T≥S(E)+U/(b+1), so f≥E and 4uT/U≥4u/(b+1). The floor loses less than one chunk, covered by the 4 min(u,f) term. Each class with k<u necessarily has u>f and E<L, and k≥4E≥E+3 and k≥4u/(b+1). Equation (3) now works for every receiver, every offset and every sequence of words. By (4) the prefix length is O(V) and the bank has 64U rows. The table is fixed before the choice of R,b. The corresponding whole-stage result is [`Broadcast.Rates.assembled`](Assemble.lean).

## Why the period matters

For m≥n the table period on some families must grow as a positive power of n if the constant in the length guarantee is to be independent of n. Use the hard family from the zero-error proof, with unused positions known to everyone. Suppose its table has period P and use R=4PL and b=L−1. A failure to isolate a receiver at one phase repeats 4L times. For periodic decoding the same holds for a decoding error on a repeated word. Thus a qualifying prefix must be perfect at every slot and costs Ω(L²). But E≤3+log₂ P and V is O(L(1+log₂ P)). A uniform constant factor requires log₂ P=Ω(L). This paper argument applies to periodic recovery behavior. [`Broadcast.Rates.period_necessary`](Period.lean) proves the [integer inequality](ProofMap.md#how-long-a-period-is-forced) for tables with the isolation guarantee. It does not bound the space needed to generate the period implicitly.

## Reading the claim narrowly

* The guarantee concerns any one missing bit. There is no prescribed identity, preference, secrecy condition, erasure channel, feedback, or claim about recovering a missing file from one of its bits.
* Decision rules, support masks, table position and side-information pattern are public setup. Sending descriptions or tracking changing caches can dominate the payload. The decoder cannot pool multiple slots. If it could accumulate observations about a repeated word, the menu lower bound would not apply.
* The lower bound covers arbitrary unflagged deterministic errors on arbitrary words. The construction's misses are recognizable failures. Unrestricted private random coins, unknown slot phase, and only average input accuracy change the model.
* The formula is a worst-case order, with loose constants. A family in which all receivers lack a common bit can be served in one bit forever. No measured speed, implementation advantage or adoption is claimed.
