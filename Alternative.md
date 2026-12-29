# A second hand argument for two regimes

AI-generated. No human review. This is an independent cross-check of the zero-miss and quarter-miss rates.

Assume m ≥ n ≥ 2, binary, per-slot encoders and decoders, deterministic. Arbitrary fixed slot maps are allowed. A window with only repeated inputs suffices for all the following lower bounds. Logs have base two.

## Depth at zero error

Take k a power of two, k ≥ 4. Use as packets the leaves of a full binary tree of height H = log k + 2k ≤ 3k. An active set of nodes at the same level describes the union of their descendant packet sets. Include as receivers all nonempty such descriptions whose prefix tree (root and every ancestor up to and including the marked nodes) has at most 24k vertices. There are at most 4^(24k+1) descriptions by listing two child flags per vertex in preorder, and at most k4^k packets.

Start with the k nodes of level log k. Each time a bit is recovered, discard the node containing it. Do this k/2 times. Partition the k/2 survivors in lexicographic order into two groups of k/4. Their prefix trees overlap only along one path, with ≤ H+1 vertices. Keep the smaller tree by number of vertices and replace each selected node by all four grandchildren. The new tree size is at most (24k+H+1)/2 + 6k/4 ≤ 24k. The new unknown set is contained in what remains. Repeat k rounds. Thus k²/2 recoveries can be forced, whatever bit the decoder chooses. For sufficiently large n take the largest power k with 4^(24k+1) ≤ n, so k = Ω(log n) asymptotically. The packet count is below n. Extra positions can be known to everyone and fixed throughout.

For a largest transcript class of uniform binary words, density is ≥ 2^(-K). Work in a subcube with all bits outside the current unknown set fixed. Correct decoding forces one of the active bits to a fixed value on this class. Fixing that bit doubles density. Fix further discarded bits to maximize density (averaging) and continue. Density ≤ 1 gives K ≥ k²/2. This works over any finite alphabet with the corresponding factors.

## Windows

For the same receiver family and a common repeated word, take all R transcripts, density ≥ 2^(-RK). For fixed outside data in the current subcube all R guesses are fixed. Their average correctness is ≥ 3/4 for every word in the class. Some guess is correct on ≥ 3/4 of the class, so fixing its bit multiplies density by ≥ 3/2. Each step can choose a different slot. This gives RK ≥ (k²/2) log(3/2), with no assumption on how the selected index varies. With b errors one can instead use any min(R,4b+1) slots.

For the additive log n, take a full binary tree on M leaves, 2M−1 ≤ n and M maximal power of two. Include one receiver per node, missing its leaves. Take uniform independent input X and random slot T of one window. Let Y be its transcript. At each internal node A, let W be outside bits. The guess from (T,Y,W) can be made valid as an index in A and has average accuracy ≥ 3/4. For either child B, the drop from H(Y | T,W) to the entropy conditional also on the discarded bits is I(Y;X_(A minus B)|T,W). For fixed (T,Y,W) the divergence of the posterior on the removed bits relative to uniform is ≥ 1−h₂(p) if the guessed index was removed, where p is posterior correctness (project to the guessed bit). Averaging over the random child removes that index with probability 1/2. Average also over observations, and use convexity and the accuracy bound. Expected drop ≥ (1−h₂(3/4))/2 per level. Telescope along a random path from a starting entropy ≤ K. For small n use one singleton. Maximizing over the two families costs only a constant factor.

## Upper bounds for the two regimes

Keep one representative bit of each missing set in a common pool, removing all other bits from the encoding. Each receiver still lacks 1 to n pool bits. For each dyadic s ≤ n, use independent XOR supports including each pool bit with probability 1/(2s). A receiver lacking r ∈ [s,2s) pool bits isolates exactly one with probability r/(2s)·(1−1/(2s))^(r−1) ≥ 1/8. O(log n) rows per size suffice by a union bound for zero error.

For b = floor(R/4), let p = min(R,ceil(log(n+1))). Choose independently for each of p slots and each size q = ceil(128(1+log(n+1)/p)) such rows. A receiver misses ≥ ceil(p/8) slots with probability at most 2^p exp(−q p/64), less than 1/n. Some schedule has < p/8 misses per period per receiver. Repeat. Any R consecutive slots contain ≤ ceil(R/p)·p/8 ≤ R/4 misses. The cost is O(log n + log² n/R). This argument addresses existence for these two regimes. For a single table that works for all parameter pairs, see [`Broadcast.Rates.common_table`](Optimal.lean).
