"""Enumerate Hommel bin multisets and verify both rational perturbations."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement

for k, step, witness in [(5, Q(1, 180), (5, 5, 3, 4, 6)),
                         (7, Q(1, 252), (7, 2, 3, 8, 8, 8))]:
    scores = {j: Q(1, j) for j in range(1, k+1)}
    scores[k+1] = Q(0)
    ordinary = scores | {k: scores[k]-step}
    special = scores | {k: scores[k]+(k-1)*step}
    h = 1/sum(scores.values())/k
    assert k*h <= 1
    for table in (ordinary, special):
        assert all(table[j] >= table[j+1] for j in range(1, k+1))
    assert h*(sum(special.values())+(k-1)*sum(ordinary.values())) == 1

    def raw(first, rest):
        return scores[first]+sum(scores[j] for j in rest)

    def changed(first, rest):
        return special[first]+sum(ordinary[j] for j in rest)

    checked = 0
    for rest in combinations_with_replacement(scores, k-1):
        for first in scores:
            assert raw(first, rest) < 1 or changed(first, rest) >= 1
            checked += 1
    first, *rest = witness
    assert raw(first, rest) < 1 == changed(first, rest)
    # A score of zero is represented by any input in (kh, 1).
    interior = {j: (Q(j)-Q(1, 2))*h for j in range(1, k+1)}
    interior[k+1] = (1+k*h)/2
    print(k, checked, raw(first, rest), changed(first, rest),
          [str(interior[j]) for j in witness])
