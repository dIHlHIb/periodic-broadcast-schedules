# What the replay establishes

Run `python3 check.py` in a clean writable copy. Use Python 3.10+ with assertions enabled and Lean 4.19.0 with Std. Put `lean` on PATH or set `LEAN` to its executable. Keep the supplied bytes intact, including LF line endings. The included Git attributes preserve them on checkout. No network access or third-party Python packages are needed. The command checks [SHA256SUMS](SHA256SUMS), runs the finite tests, then compiles the Lean files in dependency order with one worker, fresh imports and warnings treated as errors. It requires the expected axiom reports and allows only `propext`, `Classical.choice` and `Quot.sound`. The manifest detects changes relative to this copy. It provides no signature.

## Lean theorems

| Sources | What the types say |
|---|---|
| [Nest](Nest.lean), [Build](Build.lean), [Growth](Growth.lean) | Parallel and substitution rules for nested families, finite packet enumerations and option lists, and recursion at integer scales. |
| [Code](Code.lean), [Fiber](Fiber.lean), [Result](Result.lean), [Budget](Budget.lean) | The decoder sees its set, transcript and side information. `Broadcast.quadratic` constructs one family per scale for every finite alphabet of size q ≥ 2. Given M transcripts and m packets it bounds the number of simultaneous successes times q^(1+16^i) by M q^m. `everyBudget` gives the integer budget version. Idle and repeated options are allowed. Only active sets constrain success. |
| [Menu](Menu.lean), [Cost](Cost.lean) | `robust` and `robustBits` count retained inputs under unflagged errors. For n ≥ 1024 and 2^(B−1) < n, `finiteMenu` supplies a family with at most n packets and n options forcing B² < 6400 K min(R,4b+1) for a nonempty list of R codes of K bits with 4b ≤ R. It tests each receiver on repeated inputs. There is no separately specified packet cap m in this theorem. |
| [Window](Window.lean) | Given a periodic Boolean failure trace meeting the one-period tests and the two integer thresholds, `guarantee` controls all offsets and lengths. `terminal` handles zero misses. `testBudget` checks the two-term union arithmetic in the paper. |
| [Sums](Sums.lean), [Draws](Draws.lean), [Tables](Tables.lean), [Moment](Moment.lean), [Bounds](Bounds.lean), [Joint](Joint.lean), [BankTable](BankTable.lean) | `Broadcast.Rates.bankTable` proves the proposition `BankTable` in [Rates](Rates.lean). It selects one table before the receiver, start, length and prefix are chosen. This proof uses an exponential moment, a different argument from the binomial estimate in Schedule. |
| [Probe](Probe.lean), [Nonempty](Nonempty.lean) | Check the expanded BankTable statement and a singleton family. One bit works, zero bits fail and one bank row versus an empty prefix gives zero versus R misses at every start. |

For BankTable, take u ≥ 1, N < 2^u and a bank of 64u positions with at least 2u good positions per receiver. Rows may repeat. The period is 2^(2u) and each slot lists 384u positions. Full lists always hit. In the first 384k positions, 1 ≤ k < u, misses in any cyclic window of w slots up to one period satisfy (2) in [Schedule](Schedule.md). The [moment proof in prose](BankTable.md) includes the stronger integer inequality used to obtain this result.

## Hand proofs

* [Proof](Proof.md) interprets the packet and option counts, removes idle options, explains padding and takes logarithms. The random-coin observation averages a fixed-coin result.
* [Schedule](Schedule.md) gives the prescribed packet tradeoff, sampling of shorter code lists, bank generation, deterministic construction, merging across classes and budget rounding. It derives the asymptotic rates and the period obstruction. A proof for **one given bank** leaves those steps open in Lean.
* [Eight](Eight.md) proves the finite converse by hand. The graph and incidence arguments apply to arbitrary deterministic encoders. The finite search over linear pairs alone would be insufficient.
* [A second derivation](Alternative.md) checks two regimes when m ≥ n using a tree and an entropy argument. It makes no common-table construction across budgets.

[Rates](Rates.lean) states `Goal` as a definition. Its upper bound uses isolation of one unknown in a row as a sufficient recovery condition. Its lower bound tests one window of repeated words. It contains no runtime claim. Printing this definition checks its type. **There is no Lean proof of Goal.**

## Finite checks and fault tests

* [finite_tests.py](finite_tests.py) checks 2,287 distinct receivers and depth 15 for the 64-packet family. On three bits, 4,053 family and nonempty input-subset pairs work in a single transcript class, 24 need observation-dependent indices, and 4,125 pass the weaker retention test. There are 16,600 budget tests and 46 shorter class prefixes. An aligned-window error and loss of a singleton row are negative controls.
* [table_tests.py](table_tests.py) checks 1,252 moment, tail and rounding cases. It tests 87,360 receiver, prefix, start and length combinations on a single table, including zero length. Deleting a terminal hit and concentrating misses across a period boundary must break the corresponding tests.
* The [independent enumerations](crosscheck/) check all 4,140 partitions on three input bits, compute depth by maximizing each continuation separately, and test 21,029 proper class prefixes, including 7,950 longer-than-period windows. The 21,029 include the same 46 cases as [finite_tests.py](finite_tests.py), leaving 20,983 other cases. Of 127 nonempty three-bit families, 59 need one bit, 67 need two and one needs three at zero misses. With (R,b) = (4,1) or (8,2), the counts are 59 and 68 at one and two bits.
* In eight slots the minimum hit counts by prefix are 1, 3, 6, 6, 7, 7, 7, 8. A second calculation rotates the receiver, checks XOR cancellation on every word and searches the 35 cyclic orbits. Exactly 32 triples of distinct nonzero masks containing mask 1 work. The graph test counts 133,501 triangle-free graphs on seven labeled vertices. Among the 65,536 ordered pairs of linear rows, 5,796 attain the maximum of 40 served out of the 56 two- or six-missing sets.

These are exact small checks. They do not run the general polynomial construction or certify its cost.
