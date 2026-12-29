# Periodic broadcast schedules for pliable index coding

**dIHlHIb · 1.1.0** · AI systems produced the proofs, software, text and checks. No human has reviewed them.

A sender gets a fresh m-bit word in each slot. Each of at most n receivers knows all bits outside a fixed nonempty missing set and wants **any one missing bit and its index**. The sender knows the sets. The chosen index may depend on the observation. The encoder and decoders are deterministic and operate separately in each slot, with no feedback.

For **every input sequence**, each receiver may miss at most b times in **every R consecutive slots**. Let K be the least uniform bit budget per slot that suffices for every such family. A code may depend on the family. A wrong index, a wrong value or no answer counts as a miss.

## What Lean proves

For **m ≥ n ≥ 2** and every integer R ≥ 1, the two rates follow from the indicated [integer bounds](Regimes.lean). The theorem names below are in `Broadcast.Rates`.

| Miss allowance | Worst-case K | Lean theorem |
|---|---|---|
| b = 0 | Θ(log² n) | `zero_misses` |
| b = ⌊R/4⌋ | Θ(log n + log² n / R) | `quarter_misses` |

The [logarithm comparison](ProofMap.md#from-masks-to-rates) is on paper. In the second row, windows of order log n give logarithmic cost, while fixed windows still cost order log² n.

**General theorem.** [`Broadcast.Rates.goal`](Goal.lean) proves [`Broadcast.Rates.Goal`](Rates.lean) for all positive integers m, n, R and integers b ≥ 0 with 4b ≤ R. Put d = min(m,n), L(x) = ⌊log₂ x⌋ + 1 for x > 0 and L(0) = 1. Define

    E = min(L(n), L(⌊(R−1)/(b+1)⌋))
    A(d,t) = sum of min(s,t) over powers of two s ≤ d, starting at 1
    price = (b+1) A(d,E) + A(d,L(n)).

* [`achieve`](Achieve.lean) chooses **one XOR bank and one periodic table per family before R and b**. The period is at most 4(n+1)². Once R and b are known, a common prefix length k with (b+1)k ≤ 393216 · price works across slots, receivers and starts. [`common_table`](Optimal.lean) proves this for decoded outputs on every input sequence.
* [`converse`](Goal.lean) chooses a hard family for the parameters before seeing the bit budget or codes. For **arbitrary deterministic encoders**, including nonlinear ones, price ≤ 250675200 · (b+1)k whenever k bits per slot suffice even on the weaker test of repeating each word in one R-slot window.
* [`optimum`](Optimal.lean) gives the minimum K under the full sequence requirement. It proves both (b+1)K ≤ 393216 · price and price ≤ 250675200 · (b+1)K. The constants are large.
* [`period_necessary`](Period.lean) bounds the period required on some families for m ≥ n. The [proof guide](ProofMap.md#how-long-a-period-is-forced) derives the positive-power growth for a fixed approximation factor.

## Paper arguments and finite checks

[Schedule](Schedule.md) gives a separate proof including a deterministic polynomial-time construction. The runtime analysis is on paper. For [eight bits and all 255 receivers](Eight.md), **three bits per slot are optimal** for at least six successes in every eight consecutive slots. [Finite enumeration](finite_tests.py) checks the construction. The nonlinear converse is a paper argument using the full sequence requirement.

[pliable-index-length](https://github.com/dIHlHIb/pliable-index-length) established the scalar-linear order, including multiple requests. See [prior work and credits](Literature.md) for nesting, index-valued decoding and related bounds.

## Check

In a clean writable checkout, use Python 3.10+ with assertions enabled and Lean 4.19.0 with Std. Put `lean` on PATH or set `LEAN` to its executable. Run

```sh
python3 check.py
```

Require exit status zero and a final line beginning `PASS periodic broadcast schedules 1.1.0`. The [verification guide](VERIFICATION.md) maps claims to proofs and tests and explains the printed axiom lists.

[Changes](CHANGES.md) · [Citation](CITATION.cff) · [MIT for code and proofs, CC BY 4.0 for text](LICENSE)
