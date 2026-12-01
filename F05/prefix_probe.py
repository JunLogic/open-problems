"""Allow all first-step martingale couplings in the descending-prefix example."""
from fractions import Fraction as F

import numpy as np
from scipy.sparse import bmat, csr_matrix, eye, vstack

from search import certify, model_matrices, solve


def run(n, spread, pattern="flat"):
    y_mid = [F(3, 8) + F(j, 4*n) for j in range(n+1)]
    x = [F(3, 2) - 2*y for y in y_mid]
    y = [F(0), *y_mid, F(1)]
    # Give the interior branch probability 1/4 at every x; the other
    # branches hit 0 and 1 with conditional mean chosen to preserve x.
    my = [F(3, 8), *([F(1, 4*(n+1))]*(n+1)), F(3, 8)]
    # On the last transition mix identity with the endpoint kernel of mean y.
    if pattern == "flat":
        rates = [spread]*len(y)
    elif pattern == "alternating":
        rates = [spread if j % 2 else F(0) for j in range(len(y))]
    elif pattern == "left":
        rates = [spread if price <= F(1, 2) else F(0) for price in y]
    else:
        raise ValueError(pattern)
    mz = [(1-rate)*w for rate, w in zip(rates, my)]
    mz[0] += sum(rate*w*(1-price) for rate, w, price in zip(rates, my, y))
    mz[-1] += sum(rate*w*price for rate, w, price in zip(rates, my, y))
    g = tuple(np.array(values, dtype=float) for values in (x, y, y))
    A, B, f = model_matrices(g, 0.5)
    m = np.array([F(1, n+1)]*(n+1) + my + mz, dtype=float)
    B = B.tocsr()
    quotes = vstack([A, B[:len(x)]])
    target = np.r_[m, np.zeros(len(x))]
    B = B[len(x):]
    h, paths = B.shape
    exact_eq = vstack([quotes, B])
    exact_rhs = np.r_[target, np.zeros(h)]
    # Degenerate optimal faces admit many bases. A column permutation can
    # expose a simpler rational witness without changing the optimisation.
    rng = np.random.default_rng(502)
    order = np.arange(paths)
    for attempt in range(20):
        matrix = exact_eq.tocsr()[:, order]
        exact = solve(-f[order], matrix, exact_rhs)
        try:
            value = -certify(exact, -f[order], matrix, exact_rhs)
            break
        except AssertionError:
            order = rng.permutation(paths)
    else:
        raise RuntimeError("Could not reconstruct an exact martingale price certificate")
    eq = bmat([[quotes, csr_matrix((len(target), h)), csr_matrix(-target[:, None])]])
    ub = bmat([[B, -eye(h), csr_matrix((h, 1))],
               [-B, -eye(h), csr_matrix((h, 1))],
               [csr_matrix((1, paths)), csr_matrix(np.ones((1,h))), csr_matrix((1,1))]])
    rhs = np.zeros(len(target))
    caps = np.r_[np.zeros(2*h), 1]
    obj = np.r_[-f, np.zeros(h), float(value)]
    relaxed = solve(obj, eq, rhs, ub, caps)
    return value, -certify(relaxed, obj, eq, rhs, ub, caps)


if __name__ == "__main__":
    for n in (2, 4, 8):
        for spread in sorted({F(0), F(1, n*n), F(1, 4)}):
            v, ratio = run(n, spread)
            print(n, spread, v, ratio, flush=True)
        for pattern in ("alternating", "left"):
            v, ratio = run(n, F(1, 4), pattern)
            print(n, pattern, v, ratio, flush=True)
