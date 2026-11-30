"""Enumerate pure policies, solve a grid LP, and verify rational bounds."""
from itertools import product
from math import comb
from fractions import Fraction as Q

HISTORIES = ("1", "01", "11", "001", "011", "101", "111")


def policy_counts():
    policies = {}
    for mask in product((False, True), repeat=len(HISTORIES)):
        stops = {h for h, accept in zip(HISTORIES, mask) if accept}
        counts = [0] * 5
        for bits in product("01", repeat=4):
            path = "".join(bits)
            if "1" not in path:
                continue
            last = path.rindex("1") + 1
            stop = next((i for i in range(1, 4) if path[:i] in stops), 4)
            if stop == last:
                counts[path.count("1")] += 1
        policies.setdefault(tuple(counts), tuple(sorted(stops)))
    return policies


def oracle(p):
    return max(j * p * (1-p)**(j-1) for j in range(1, 5))


def win(counts, p):
    return sum(c * p**k * (1-p)**(4-k) for k, c in enumerate(counts))


def optimise():
    import numpy as np
    from scipy.optimize import linprog, root

    policies = policy_counts()
    grid = np.linspace(0, 1, 20001)
    matrix = np.column_stack([win(c, grid) for c in policies])
    v = np.maximum.reduce([j * grid * (1-grid)**(j-1) for j in range(1, 5)])
    result = linprog([0]*len(policies)+[1],
                     A_ub=np.column_stack([-matrix, -np.ones(len(grid))]),
                     b_ub=-v, A_eq=[[1]*len(policies)+[0]], b_eq=[1],
                     method="highs")
    if not result.success:
        raise RuntimeError(result.message)
    print("Grid optimum:", result.fun)
    for c, w in zip(policies, result.x):
        if w > 1e-9:
            print(c, policies[c], w)
    support = [(float(p), float(-w)) for p, w in zip(grid, result.ineqlin.marginals)
               if w < -1e-9]
    print("Dual support:", support)

    from numpy.polynomial import Polynomial

    first, second = (0, 2, 2, 3, 1), (0, 3, 1, 2, 1)
    a = Polynomial(power_coefficients(first))
    b = Polynomial(power_coefficients(second))-a
    low = Polynomial(oracle_power(4))-a
    high = Polynomial(oracle_power(1))-a

    def residual(z):
        x, y, w = z
        return [low.deriv()(x)-w*b.deriv()(x), high.deriv()(y)-w*b.deriv()(y),
                low(x)-high(y)-w*(b(x)-b(y))]

    refined = root(residual, [support[0][0], support[-1][0],
                              result.x[list(policies).index(second)]], tol=1e-12)
    if max(abs(v) for v in refined.fun) > 1e-12:
        raise RuntimeError(refined.message)
    x, y, w = refined.x
    print(f"Refined low p={x:.15f}, high p={y:.15f}, B weight={w:.15f}, "
          f"regret={low(x)-w*b(x):.15f}")


def bernstein(power, left, right):
    """Degree-four Bernstein coefficients after p = left+(right-left)t."""
    scaled = [
        sum(power[j]*comb(j, i)*left**(j-i) for j in range(i, 5))
        * (right-left)**i for i in range(5)
    ]
    return [sum(scaled[i]*Q(comb(k, i), comb(4, i)) for i in range(k+1))
            for k in range(5)]


def nonnegative(power, left, right, depth=0):
    if min(bernstein(power, left, right)) >= 0:
        return 1
    assert depth < 32, (left, right)
    middle = (left+right)/2
    return (nonnegative(power, left, middle, depth+1)
            + nonnegative(power, middle, right, depth+1))


def power_coefficients(counts):
    return [sum(counts[k]*comb(4-k, j-k)*(-1)**(j-k) for k in range(j+1))
            for j in range(5)]


def oracle_power(j):
    return [0] + [j*comb(j-1, k)*(-1)**k for k in range(j)] + [0]*(4-j)


def subtract(a, b):
    return [x-y for x, y in zip(a, b)]


def bound_product(a, b):
    products = [x*y for x, y in product(a, b)]
    return min(products), max(products)


def certify_exact(first, second, policies, lower, x, y):
    # Bracket the equalising mixture and localise both worst cases.
    w_lo, w_hi = Q("0.5820112519"), Q("0.5820112520")
    low = (Q("0.151"), Q("0.153"))
    high = (Q("0.715"), Q("0.718"))
    endpoints = (Q(0), *low, *high, Q(1))
    outside = list(zip(endpoints[::2], endpoints[1::2]))

    for w in (w_lo, w_hi):
        mix = power_coefficients([(1-w)*a+w*b for a, b in zip(first, second)])
        for j in range(1, 5):
            slack = subtract(mix, oracle_power(j))
            slack[0] += lower
            for left, right in outside:
                nonnegative(slack, left, right)

        # At w_lo the low peak is larger. At w_hi the high peak is larger.
        sample, other, branch = (x, high, 1) if w == w_lo else (y, low, 4)
        sampled_regret = oracle(sample)-(1-w)*win(first, sample)-w*win(second, sample)
        slack = subtract(mix, oracle_power(branch))
        slack[0] += sampled_regret-Q("0.000000000001")
        nonnegative(slack, *other)

    # Verify the supporting prior for ANY pair of maximisers in the boxes.
    a = power_coefficients(first)
    b = subtract(power_coefficients(second), a)
    bx = bernstein(b, *low)
    minus_by = [-v for v in bernstein(b, *high)]
    assert min(bx) > 0 and min(minus_by) > 0
    for c in policies.keys()-{first, second}:
        gap = subtract(a, power_coefficients(c))
        gx, gy = bernstein(gap, *low), bernstein(gap, *high)
        assert bound_product(minus_by, gx)[0]+bound_product(bx, gy)[0] > 0
    print("Certified exact minimax characterisation by an equal-peak mixture.")


def certify():
    policies = policy_counts()
    first, second = (0, 2, 2, 3, 1), (0, 3, 1, 2, 1)
    assert policies[first] == ("001",) and policies[second] == ("001", "01")
    w = Q("0.582011251961143")
    mix = power_coefficients([(1-w)*a+w*b for a, b in zip(first, second)])
    lower, upper = Q("0.100139914728630"), Q("0.100139914728631")
    pieces = 0
    for j in range(1, 5):
        # Certify every oracle branch on the whole interval.
        branch = oracle_power(j)
        slack = [a-b for a, b in zip(mix, branch)]
        slack[0] += upper
        pieces += nonnegative(slack, Q(0), Q(1))

    x, y = Q("0.151681566026223"), Q("0.716163277402537")
    bx = win(second, x)-win(first, x)
    by = win(second, y)-win(first, y)
    lam = -by/(bx-by)
    assert 0 < lam < 1
    expected = lambda c: lam*win(c, x)+(1-lam)*win(c, y)
    dual = lam*oracle(x)+(1-lam)*oracle(y)-expected(first)
    assert expected(first) == expected(second)
    assert all(expected(c) <= expected(first) for c in policies)
    assert lower < dual <= upper
    print(f"Certified {lower} <= minimax regret <= {upper}")
    print(f"{len(policies)} distinct pure polynomials, {pieces} Bernstein intervals")
    print(f"Interval width {upper-lower}, dual bound (decimal) {float(dual):.17g}")
    certify_exact(first, second, policies, lower, x, y)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--optimise", action="store_true", help="run the SciPy grid LP")
    if parser.parse_args().optimise:
        optimise()
    certify()
