# Release notes for 1.1.0

Lean 4.19.0 now proves the [general scheduling theorem](Goal.lean), `Broadcast.Rates.goal`. The following steps are newly machine-checked.

* [`achieve`](Achieve.lean) constructs the banks and combines all receiver classes in one periodic table chosen before the window and miss allowance. [`common_table`](Optimal.lean) verifies XOR recovery on every input sequence.
* [`converse`](Goal.lean) proves both terms of the lower bound with a prescribed number of input bits, for arbitrary deterministic encoders. It needs only a single window tested on repeated words.
* [`optimum`](Optimal.lean) bounds the minimum uniform bit budget. [`zero_misses` and `quarter_misses`](Regimes.lean) give the integer inequalities for the two headline rates.
* [`period_necessary`](Period.lean) proves a lower bound on the period of tables meeting the cost guarantee across budgets.
