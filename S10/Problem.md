# S10 · Last-success stopping with unknown odds

Observe n independent Bernoulli trials with the same unknown success
probability p in (0, 1). A randomised, p-blind stopping rule wins by
stopping on the final success. For fixed n, find a rule minimising the
supremum over p of the known-p oracle win probability minus the rule's
win probability. Prove both attainability and the lower bound for every
admissible rule.

The current write-up covers n = 2, 3, 4. Lean covers n = 2 and 3.
The four-trial argument uses an exact Python certificate.

Source: [Paindaveine, homogeneous unknown-odds model](https://arxiv.org/html/2604.07183v3).
