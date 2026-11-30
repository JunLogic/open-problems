"""Exact finite checks for the fixed-cardinality worst-pair example."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product

support = (0, 1, 3)
atoms = list(product(support, repeat=3))
pairs = list(combinations(range(3), 2))


def cost(x, i, j):
    return max(x[i] + x[j] - 2, 0)


def average(x):
    return Q(sum(cost(x, i, j) for i, j in pairs), 3)


def check_law(seeds):
    law = dict.fromkeys(atoms, Q(0))
    for seed in seeds:
        orbit = set(permutations(seed))
        for atom in orbit:
            law[atom] += Q(1, len(seeds)*len(orbit))
    assert sum(law.values()) == 1
    for i, value in product(range(3), support):
        assert sum(w for x, w in law.items() if x[i] == value) == Q(1, 3)
    return [sum(w*cost(x, i, j) for x, w in law.items()) for i, j in pairs]


assert {average(x) for x in atoms if sum(x) == 4} == {1}
assert check_law([(0, 1, 3)]) == [1]*3

# Fit an additive minorant to the costs on the three support orbits.
a1 = average((1, 1, 1))/3
a0 = (2*average((0, 0, 3))-average((0, 3, 3)))/3
a3 = (2*average((0, 3, 3))-average((0, 0, 3)))/3
additive = dict(zip(support, (a0, a1, a3)))
assert all(sum(additive[v] for v in x) <= average(x) for x in atoms)
# Each symbol has expected count 1, so this minorant bounds the worst pair.
assert sum(additive.values()) == Q(8, 9)
assert check_law([(1, 1, 1), (0, 0, 3), (0, 3, 3)]) == [Q(8, 9)]*3
print("Constant-sum optimum 1, unrestricted optimum 8/9.")
