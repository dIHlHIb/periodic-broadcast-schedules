# Eight slots, eight bits, three transmissions

The upper bound is a [finite enumeration](finite_tests.py). The nonlinear lower bound is a paper proof with independent [graph](crosscheck/finite.py) and [incidence](crosscheck/neighbors.py) checks. AI generated the proof and tests. No human has reviewed them.

**Three bits are necessary and sufficient** to serve every one of the 255 nonempty unknown sets on eight bits with at most two misses per receiver in every eight consecutive slots. This uses the fresh-word guarantee of [the scheduling theorem](Schedule.md). The lower bound even permits arbitrary nonlinear coding and observation-dependent packet choices. The finite optimum for the weaker repeated-word test is not asserted.

## Construction

Index bits 0 through 7. In slot zero use the following ordered supports, then rotate every position forward by one modulo eight at each slot.

    {0}, {2,3}, {1,4,6}, {1}, {5}, {2}, {4}, {7}

Each transmission is the XOR on its support. Use the first row containing exactly one unknown. From the first three rows the 255 receivers split into 116 that succeed six times, 80 that succeed seven times, and 59 that succeed eight times. Every length-eight window has the same multiset of slots. Five rows guarantee at least seven hits for each receiver and eight give all eight. Only the three-row claim is optimized here.

To reproduce the histogram by hand, let B be an unknown set and shift it by each of 0 through 7. Count a hit if the shifted set contains 0, meets {2,3} once or meets {1,4,6} once. [finite_tests.py](finite_tests.py) runs this finite proof with the supports shifted instead. Recovery depends only on the support, so there is no input-word sampling.

## Why two cannot work

Consider a slot and call a receiver served if its deterministic decoder is correct for **every** input in that slot. In any eight consecutive slots each receiver must be served in at least six. Otherwise choose a failing input independently for that receiver in three separate slots. Those choices are permitted even if they spoil no other receiver. This reduction would fail with just one repeated input. Consecutiveness matters too. The receiver missing only bit 5 fails at every one of slots 0, 8, …, 56 with the three-row construction.

Make an eight-vertex graph by including edge ij when the receiver missing exactly i and j is served. No two inputs differing exactly at i,j can then have the same transcript. All known values agree, and either possible returned bit would have to be different. This argument handles choice of the bit after observing the transcript.

* In an arbitrary two-bit slot, color vertex i by the transcript of the word having just bit i set. This is a proper coloring with at most four colors. At least four of the 28 pairs are monochromatic because splitting eight vertices as evenly as possible minimizes the sum of within-class pair counts. Thus there are at most 24 edges.
* If the receiver missing **all eight** bits is served, choose a largest transcript class. At least 64 words lie in it. The receiver has no side information, so every word in that class has the same bit at one fixed position j. Project off j. The class occupies at least half of a seven-dimensional binary cube. For any edge avoiding j, flipping its two coordinates moves the projected class disjointly off itself. If any such edge exists, the class has exactly half the cube and every such flip exchanges the two halves. No odd cycle is possible because flipping the edges around a cycle changes each bit twice. Equivalently, a path from a chosen root in each component has a well-defined parity. The graph off j is bipartite with at most 3·4=12 edges. Allow seven more at j for a total of 19.

The all-missing receiver requires at least six of the second type of slot. At most 6·19+2·24=162 pair services are possible, while 28·6=168 are required. This proves the converse even without a limitation on period.

## A second proof of the pair counts

Select 64 words from one transcript class. In general use d = 8 coordinates. If the all-missing receiver is served, one coordinate is fixed on the class. Delete it and use d = 7. For each center w in the d-cube let h(w) be the number of its one-flip neighbors among the 64 words. Then Σh = 64d. Each pair of these neighbors differs in exactly two positions. That pair of positions cannot be served. It contributes at most 64 times, since flipping its smaller position takes contributing centers injectively into the chosen words.

The sum of h(w)(h(w)−1)/2 is smallest when the integers differ by at most one, by moving one unit from a larger value to a smaller one. In eight dimensions the minimum is 256 (all twos). In seven it is 576 (64 threes and 64 fours). This rules out at least four or nine of the 28 pairs, respectively, giving the same 24 and 19 caps. [The incidence check](crosscheck/neighbors.py) verifies the integer estimates and translations. It uses no graph theorem.

## A separate check and two traps

For binary linear rows u,v a fixed receiver can recover exactly if some row among u,v,u XOR v meets its unknowns once. Indeed the observation after subtracting known values is the restriction of the two-row map. A coordinate is fixed on a fiber precisely if its unit row is in that restricted span. If none is fixed, even choosing the index after seeing the observation cannot help. [The mask search](finite_tests.py) tests all 65,536 ordered pairs. [The column count](crosscheck/finite.py) checks the result by multiplicities. At most 40 of the 56 receivers with two or six unknowns are served in any slot, below the required average of 42. This smaller search space alone would not justify the nonlinear lower bound.

Aligned blocks do not suffice. The cyclic failure trace 0000001111000000 has two failures in each aligned eight-slot block and four in one shifted block. And a majority vote on returned pairs need not work. On the all-zero word, three entries could return distinct correct pairs (0,0), (1,0), (2,0) and a fourth return (3,1). No pair has a majority. Equation (1) in [Schedule](Schedule.md) uses counting instead.
