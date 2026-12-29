# A quadratic nesting construction for pliable index coding

AI generated the mathematics, proofs and text. No human has reviewed it.

[`Broadcast.quadratic`](Result.lean) proves the finite counting bound below. [`Broadcast.everyBudget`](Budget.lean) gives the integer budget version. Averaging over random coins, padding to exactly n receivers and converting to logarithms are paper arguments.

## Statement

There are m independent q-ary packets. A receiver with nonempty unknown set R knows the packets outside R. From one common broadcast and those known values it must output the index and value of one member of R. The sender knows the family. All functions can be nonlinear. The choice of index may depend on the observation. There is no distributional promise on the data for a zero-error code.

For each integer i ≥ 0 there is a deterministic family with at most 2^(10·4^i) receivers and at most 2^(5·4^i) packets such that any code with M possible broadcasts is **simultaneously correct** on at most an M/q^(1+16^i) fraction of all inputs. This holds for every integer q ≥ 2. For public or private random coins independent of uniform inputs, fix all coins first and average the same bound, assuming the same maximum alphabet size for each coin outcome.

Consequently the worst zero-error cost with n receivers in packet units is Ω(log² n), with no restriction on packet length. This matches the order of the known binary upper bound. For n ≥ 1024 choose the largest i with 2^(10·4^i) ≤ n. Then log₂ n < 40·4^i, so even (log₂ n)²/1600 packets are insufficient. Repetitions and the bookkeeping empty set can be removed. To reach exactly n distinct receivers, give each extra receiver its own new singleton unknown, known to all other receivers. Condition on these new values to retain the bound. The converse concerns a worst case over families, allowing the number of packets to vary.

## The proof

Use a finite list F of subsets of a finite set X. Length counts repetitions. Include ∅ as an idle option, never as an actual receiver. Say that S ⊆ X supports depth zero unconditionally. It supports depth h+1 if some nonempty R in F contained in S has the following property. For every x in R, R minus x supports depth h. Write h for any certified depth of X. In complements this is the nesting rule of [Tulasi Sowjanya B. and Prasad Krishnan](https://arxiv.org/pdf/2511.01539v2#page=3) (2025, Definition 1 and Theorem 1), with a nonempty first level as in their Appendix A. A strategy records which receiver to use at each step.

**Counting.** Fix the broadcast and restrict to inputs on which every receiver is correct. Suppose a sublist of distinct such inputs agrees outside S. If S supports depth h, the sublist has size at most q^(|S|−h). Indeed h ≤ |S| by descent. At depth zero use the trivial count. Otherwise partition the sublist by the values in S outside R. Within each nonempty part all observations at R agree, so a single x in R and its value are fixed throughout that part. The remaining variation lies in R minus x. Induction gives at most q^(|R|−1−(h−1)) possibilities there. Multiply by at most q^(|S|−|R|) parts. Summing over broadcasts proves the claim once the parameters are verified. No index is fixed across different parts. This is why the argument applies to observation-dependent decoders.

**Parallel composition.** On two disjoint packet sets use every union of one option from each list, including the two idle choices. Lengths multiply, packet counts add, depths add. Play both strategies simultaneously, with an idle option for any exhausted strategy. A revealed index belongs to one active side. Advance just that strategy, keeping the other choice available. The new union lies inside the old one minus the revealed index. Induction on the total remaining depth proves the rule.

**Substitution.** On X × Y, for F on X and G on Y, offer every outer cylinder R × Y for R in F, and every inner set {x} × T for x in X and T in G. The option count is |F|+|X|·|G|. The packet count is |X|·|Y|. Depths h,k ≥ 1 give depth h+k−1. For h=1 choose a point of the first outer receiver and play the inner strategy in that block. For h>1 play the first cylinder. Upon revelation of (x,y), discard the entire x block and recurse on the outer continuation and the same inner strategy. The last outer step was replaced, so one must subtract one.

**Growth.** Start with the four options on two packets, depth two. To make the next family, form four parallel copies and substitute that product into itself. With m packets, r options and guaranteed depth h the next triple is

    m' = (4m)²,     r' = (1+4m)r⁴,     h' = 8h−1.

By induction at stage i, writing a = 2^i,

    log₂ m ≤ 5a−4,     log₂ r ≤ 5a²−3a,     h ≥ 1+a³.

For the first bound double the old exponent after adding two. For the second use log₂(1+4m) ≤ 3+log₂ m ≤ 5a−1. Thus the new exponent is at most 20a²−7a−1 ≤ 20a²−6a. For depth, 8(1+a³)−1 ≥ 1+(2a)³.

Finally stack as many copies of the family as the value of a. Start from a one-packet family of depth one, then put a fresh outer copy on top at each step. After d layers depth is at least 1+d·a³ and packet count is m^d. The list length obeys r₀=2, r_{d+1}=r+m r_d, whence r_d ≤ r(2m)^d since m≥1 and r≥2. At d=a the log length is at most 5a²−3a+a(5a−3) ≤ 10a². This proves all three estimates. Keeping the intermediate message exponent small and only then paying for a long substitution chain is essential to this calculation.

