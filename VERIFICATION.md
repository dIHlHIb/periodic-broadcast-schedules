# Verification guide

Use a clean, writable checkout, Python 3.10+ with assertions enabled and Lean 4.19.0 with Std. Put `lean` on PATH or set `LEAN` to its executable. No network or third-party Python packages are needed.

```sh
python3 check.py
```

Require exit status zero and the final `PASS periodic broadcast schedules 1.1.0` line with elapsed time. [The checker](check.py) compares the file inventory and bytes with [SHA256SUMS](SHA256SUMS). It skips the root Git metadata directory or worktree file. [Git attributes](.gitattributes) preserve LF endings. The manifest detects drift within a copy and provides no signature.

The command runs the finite tests below and builds all 48 Lean modules from source in dependency order. It uses an empty import directory, one worker and warnings as errors. [Probe.lean](Probe.lean) runs with trust level zero. The output includes the axiom dependencies of `Broadcast.Rates.goal` and the other main theorems. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The checker requires the expected set of reports. Probe also guards the exact lists for the main results.

## What the theorem says

Lean names in this section are in `Broadcast.Rates` unless qualified. [`goal`](Goal.lean) proves the [proposition `Goal`](Rates.lean) with C = 250,675,200. This joins two different orders of choice. The [proof guide](ProofMap.md) explains the estimates.

| Claim | Lean proof and scope |
|---|---|
| One periodic table | [`achieve`](Achieve.lean) proves `Achieve C` for C ≥ 393,216. For positive m,n, fix a family of at most n nonempty missing sets on m bits. Choose a bank, a table and a period P with 0 < P ≤ 4(n+1)². **Then** for every R ≥ 1 and 0 ≤ 4b ≤ R choose one K. It fits every slot and controls isolation failures for each receiver and every start. Bank and slot lengths are bounded by C A(min(m,n),L(n)). |
| Actual recovery | [`Binary.decode`](Decoder.lean) turns an isolating XOR into a correct index and value. [`table_valid` and `common_table`](Optimal.lean) prove that one table serves **all word sequences**. Failure to isolate counts against this construction even if some decoder could recover by combining rows. |
| Arbitrary encoders | [`converse`](Goal.lean) proves `Converse 250675200`. For each m,n,R,b in range it selects a family before K and the R codes. [`Broadcast.Code`](Code.lean) accepts any function from binary words to a transcript in `Fin (2^K)`. The reader sees the missing set, transcript and known values. The chosen index can depend on these. Neither linearity nor isolation is required. |
| Scope of the lower bound | [`Broadcast.allows`](Cost.lean) requires at least R−b successes per receiver on **each repeated word** in one list of R slots. [`Broadcast.hits`](Menu.lean) tests both index membership and value. [`repeated`](Optimal.lean) derives this weaker test from the full guarantee by taking the constant sequence and start zero. The separation example in [Schedule](Schedule.md#service-guarantee) is a paper argument. |
| Minimum uniform K | [`optimum`](Optimal.lean) proves both integer inequalities in the [README](README.md) for positive m,n,R and 4b ≤ R. Here `sufficient` allows a different code sequence per family, and `optimal` takes the least sufficient K. This equals the maximum of the family minima in [Schedule](Schedule.md#service-guarantee) by a paper argument. There are finitely many families, and padding a shorter transcript to the maximum length preserves every output. |
| Two regimes | [`zero_misses` and `quarter_misses`](Regimes.lean) require n ≤ m, n > 0 and R > 0. They use L(n) = ⌊log₂ n⌋+1, even at n=1. The quarter case uses natural division R/4 and multiplies through by R. The [paper comparison with log₂ n](ProofMap.md#from-masks-to-rates) assumes n ≥ 2. |
| Period obstruction | [`period_necessary`](Period.lean) supplies one family for all tables, periods P and factors C when m ≥ n ≥ 1. For a periodic table meeting the isolation and cost bounds across budgets, L(n) ≤ 2,457,600 C (L(P)+3). The positive-power conclusion [follows on paper](ProofMap.md#how-long-a-period-is-forced). |

[Probe](Probe.lean) prints `Goal`, `Achieve` and `Converse`. It type-checks `goal` against the expanded quantifiers, independently of the name `Goal`. It also checks the encoder and reader interface, the definitions of success, window length, price and optimality, and the exported bank, sequence, rate and period statements. An incompatible statement fails Lean elaboration even if the manifest is updated. [Nonempty](Nonempty.lean) checks the singleton example. One bit works (`goodList`), zero bits fail (`badZero`), and one row versus an empty prefix gives zero versus R misses at any start (`windowOne`).

## Supporting results

* [`Broadcast.parallel` and `Broadcast.substitute`](Nest.lean), [`Broadcast.stack`](Build.lean) and [`Broadcast.construction`](Growth.lean) give the nesting rules and counts. [`Broadcast.quadratic`](Result.lean) chooses one family per scale for every alphabet size q ≥ 2. With m packets and M possible transcripts, the fraction of simultaneous successes is at most M/q^(1+16^i). [`Broadcast.everyBudget`](Budget.lean) gives the integer budget version. Idle and repeated options count toward length. Only active sets constrain success.
* [`Broadcast.robust`](Menu.lean) and [`Broadcast.robustBits`](Cost.lean) bound retained inputs under unflagged errors. For n ≥ 1024 and 2^(B−1) < n, [`Broadcast.finiteMenu`](Cost.lean) forces B² < 6400 K min(R,4b+1) on a family with at most n packets and n options. The general converse uses [`Lower.hard`](Packed.lean) to fit a prescribed m, [`Lower.sampled_words`](GoodMenu.lean) for a list sampled with replacement and [`Lower.price_full` and `Lower.price_short`](Prices.lean) for the two costs.
* [`Bank.generate`](Bank.lean) supplies the bank for each class. For u ≥ 1 and N < 2^u, [`bankTable`](BankTable.lean) needs at least 2u good positions per receiver among 64u, allowing repetitions. It selects one table of period 2^(2u) with 384u positions per slot. Full slots always hit. Prefixes of 384k positions, 1 ≤ k < u, satisfy (2) in [Schedule](Schedule.md) on every cyclic window up to one period. See the [moment proof](BankTable.md).
* [`Broadcast.Window.guarantee` and `terminal`](Window.lean) extend the tests to every start and length under the stated thresholds. `Broadcast.Window.testBudget` checks the two-term union arithmetic in the paper. [`make_class`](LocalPlan.lean), [`allocate` and `stopping`](Allocation.lean) and [`assembled`](Assemble.lean) combine the classes and control prefix cost.

## Paper proofs

* [Schedule](Schedule.md) gives a deterministic polynomial-time procedure by conditional expectations. Lean proves existence by finite counting and classical choice. The paper uses different mask probabilities, a binomial tail and incremental prefixes. Its runtime analysis and these particular algorithmic choices are paper arguments.
* [Proof](Proof.md) explains padding, logarithms and the random-coin consequence of the fixed-code bound. [Alternative](Alternative.md) derives two rates by a separate tree and entropy argument.
* [Eight](Eight.md) proves the eight-bit nonlinear converse on paper using fresh inputs. Its graph and incidence bounds cover arbitrary deterministic encoders. The smaller search over linear pairs alone would be insufficient. [Literature](Literature.md) gives sources and limits of the prior-work review.

## Finite checks

* [finite_tests.py](finite_tests.py) checks 2,287 distinct receivers and depth 15 on 64 packets. On three bits, 4,053 family and nonempty input-subset pairs work in a single transcript class, 24 need observation-dependent indices, and 4,125 pass the weaker retention test. The paper allocation rule sees 16,600 budgets and 46 proper class prefixes. An aligned-window error and loss of a singleton row are negative controls.
* [table_tests.py](table_tests.py) checks 1,252 moment, tail and rounding cases and 87,360 receiver, prefix, start and length combinations, including zero length. Deleting a terminal hit and concentrating misses across a period boundary must break the corresponding tests.
* [bank_tests.py](bank_tests.py) builds six small banks by conditional expectations, including duplicate sets and an empty class. It checks 28,162 XOR recoveries and 34,160 budgets for the whole-stage rule in the Lean proof. Of the 44,344 class prefixes that are proper under the original rule, 559 have windows longer than a class period. The script tests removal of the proportional term only on those 44,344 prefixes. The change would violate the share inequality in 21,528 of them.
* [depth.py](crosscheck/depth.py) maximizes each continuation separately. [budget.py](crosscheck/budget.py) checks 21,029 proper class prefixes, including 7,950 longer-than-period windows. The 21,029 include the same 46 cases as [finite_tests.py](finite_tests.py), leaving 20,983 other cases.
* [small.py](crosscheck/small.py) enumerates all 4,140 partitions on three input bits. Of 127 nonempty families, 59 need one bit, 67 need two and one needs three at zero misses. With (R,b) = (4,1) or (8,2), the counts are 59 and 68 at one and two bits.
* [finite_tests.py](finite_tests.py) and [finite.py](crosscheck/finite.py) check the eight-slot minima by prefix of 1, 3, 6, 6, 7, 7, 7, 8. The second rotates receivers and checks XOR cancellation on every word. [rotate.py](crosscheck/rotate.py) searches 35 cyclic orbits. Among unordered triples of distinct nonzero eight-bit masks containing mask 1, exactly 32 give every receiver at least six hits in eight rotations when a hit requires a single transmitted row to isolate a missing bit.
* [finite.py](crosscheck/finite.py) counts 133,501 triangle-free graphs on seven labeled vertices. Among 65,536 ordered pairs of linear rows, 5,796 attain the maximum of 40 served out of 56 two- or six-missing sets. [neighbors.py](crosscheck/neighbors.py) verifies the integer incidence estimates and cube translations in the second paper proof.

These are exact small checks. They do not run the general polynomial construction or certify its cost.
