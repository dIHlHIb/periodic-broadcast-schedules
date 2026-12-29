# Periodic broadcast schedules for pliable index coding

**dIHlHIb · 1.0.0** · AI systems produced the proofs, software, text and checks. No human has reviewed them.

In each slot a sender encodes a fresh binary word. Each receiver knows the bits at fixed positions and wants **any one missing bit and its index**. How many bits per slot let each receiver miss at most b times in every R consecutive slots, for any input sequence?

**Hand result.** For n ≥ 2 receivers and at least n input bits, the worst-case cost per slot has these orders.

| Miss allowance | Bits sent |
|---|---|
| None | Θ(log² n) |
| b = ⌊R/4⌋ | Θ(log n + log² n / R) |

With a 25% miss allowance, windows of order log n bring the cost down to logarithmic. Fixed windows still cost order log² n. One [periodic table](Schedule.md) works across budgets by varying the length of each slot’s XOR prefix. For [eight bits](Eight.md), **three bits per slot are optimal** to serve each of 255 receivers at least six times in every eight consecutive slots.

[pliable-index-length](https://github.com/dIHlHIb/pliable-index-length) established the scalar-linear order, including multiple requests. Here the one-request lower bound allows nonlinear senders. The sender knows the missing sets. There is no feedback or pooling across slots. The construction has large constants.

## Check

Use a clean writable copy with Python 3.10+ (assertions enabled) and Lean 4.19.0 with Std on PATH. Run in this directory.

```sh
python3 check.py
```

Require exit status zero and a final line beginning `PASS periodic broadcast schedules`. [Lean](VERIFICATION.md) proves the nesting and counting results and the table theorem for a given bank. The full rate theorem, algorithm and eight-bit converse are hand arguments. `Broadcast.Rates.Goal` is a proposition without a Lean proof.

[Prior work](Literature.md) · [Changes](CHANGES.md) · [MIT for code and proofs, CC BY 4.0 for text](LICENSE)
