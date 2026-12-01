"""Worst one-sided price excess per unit full-history drift, at fixed quotes."""
import argparse
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix, bmat, eye, vstack


def grid_data(n, model):
    """n is even. Generate quotes from explicit martingale transitions."""
    y = np.arange(n + 1) / n
    x = y.copy()
    # Uniform first price. For 'spread', one martingale step to the
    # same point or an endpoint, with weights giving conditional mean x.
    mx = np.ones(len(x)) / len(x)
    my = mx.copy()
    if model == "spread":
        my /= 2
        my[[0, -1]] += 0.25
    z = np.array([0, 0.5, 1.0])
    # Mix the bracketing kernel on z and the endpoint-only kernel.
    middle = 0.5 * (1 - np.abs(2 * y - 1))
    high = y - middle / 2
    mz = np.array([my @ (1 - middle - high), my @ middle, my @ high])
    return (x, y, z), (mx, my, mz)


def model_matrices(g, k):
    x, y, z = g
    i, j, l = np.indices(tuple(map(len, g))).reshape(3, -1)
    cols = np.arange(i.size)
    marg = coo_matrix((np.ones(3 * i.size),
                       (np.r_[i, len(x) + j, len(x) + len(y) + l],
                        np.tile(cols, 3)))).tocsr()
    # One first-step row per x; one second-step row per (x,y).
    drift = coo_matrix((np.r_[y[j] - x[i], z[l] - y[j]],
                        (np.r_[i, len(x) + i * len(y) + j], np.tile(cols, 2))),
                       shape=(len(x) * (1 + len(y)), i.size)).tocsr()
    payoff = np.maximum((x[i] + y[j] + z[l]) / 3 - k, 0)
    return marg, drift, payoff


def solve(obj, eq, rhs, ub=None, cap=None):
    fit = linprog(obj, A_eq=eq, b_eq=rhs, A_ub=ub, b_ub=cap, bounds=(0, None),
                  method="highs", options={"primal_feasibility_tolerance": 1e-9,
                                           "dual_feasibility_tolerance": 1e-9})
    if not fit.success:
        raise RuntimeError(fit.message)
    return fit


def rational(value):
    return F(float(value)).limit_denominator(10**7)


def sparse_product(matrix, vec):
    matrix = matrix.tocsr()
    out = [F(0)] * matrix.shape[0]
    for i in range(matrix.shape[0]):
        start, stop = matrix.indptr[i:i+2]
        out[i] = sum((rational(a) * vec[j] for a, j in
                      zip(matrix.data[start:stop], matrix.indices[start:stop])), F(0))
    return out


def certify(fit, obj, eq, rhs, ub=None, cap=None):
    """Check exact primal feasibility, dual feasibility and equal objectives."""
    primal = list(map(rational, fit.x))
    dual = list(map(rational, fit.eqlin.marginals))
    assert min(primal) >= 0
    assert sparse_product(eq, primal) == list(map(rational, rhs))
    lhs = sparse_product(eq.T, dual)
    dual_value = sum(d * rational(v) for d, v in zip(dual, rhs))
    if ub is not None:
        z = list(map(rational, fit.ineqlin.marginals))
        assert max(z) <= 0
        assert all(a <= rational(b) for a, b in zip(sparse_product(ub, primal), cap))
        dual_value += sum(d * rational(v) for d, v in zip(z, cap))
        lhs = [a+b for a, b in zip(lhs, sparse_product(ub.T, z))]
    c = list(map(rational, obj))
    assert all(a <= b for a, b in zip(lhs, c))
    assert sum(a*b for a, b in zip(c, primal)) == dual_value
    return dual_value


def worst(g, mu, k, exact_checks=False):
    A, B, f = model_matrices(g, k)
    m = np.concatenate(mu)
    h, paths = B.shape
    exact = solve(-f, vstack([A, B]), np.r_[m, np.zeros(h)])
    value = -exact.fun
    if exact_checks:
        value = float(-certify(exact, -f, vstack([A, B]), np.r_[m, np.zeros(h)]))
    # p is a scaled path law, u bounds signed defects, theta is total mass.
    eq = bmat([[A, csr_matrix((len(m), h)), csr_matrix(-m[:, None])]])
    ub = bmat([[B, -eye(h), csr_matrix((h, 1))],
               [-B, -eye(h), csr_matrix((h, 1))],
               [csr_matrix((1, paths)), csr_matrix(np.ones((1, h))),
                csr_matrix((1, 1))]])
    res = solve(np.r_[-f, np.zeros(h), value], eq, np.zeros(len(m)), ub,
                np.r_[np.zeros(2 * h), 1])
    if exact_checks:
        # The homogeneous dual can be highly degenerate. Find a separate
        # minimum-l1 hedge at the candidate sharp norm to get simple fractions.
        from scipy.sparse import hstack
        rate = rational(-res.fun)
        cap = float(rate)
        # Static positions and dynamic positions each split by sign.
        superhedge = hstack([-A.T, A.T, -B.T, B.T]).tocsr()
        cost = csr_matrix(np.r_[m, -m, np.zeros(2*h)][None, :])
        h_bounds = [(0, None)]*(2*len(m)) + [(0, cap)]*(2*h)
        hedge = linprog(np.ones(superhedge.shape[1]), A_eq=cost, b_eq=[value],
                        A_ub=superhedge, b_ub=-f, bounds=h_bounds, method="highs")
        if not hedge.success:
            raise RuntimeError(hedge.message)
        positions = list(map(rational, hedge.x))
        assert min(positions) >= 0 and max(positions[2*len(m):]) <= rate
        assert sparse_product(cost, positions) == [rational(value)]
        assert all(a <= -rational(b) for a, b in
                   zip(sparse_product(superhedge, positions), f))
        primal = list(map(rational, res.x))
        assert min(primal) >= 0 and not any(sparse_product(eq, primal))
        assert all(a <= b for a, b in zip(sparse_product(ub, primal), [0]*(2*h)+[1]))
        assert sum(rational(a)*b for a,b in zip(f, primal)) - rational(value)*primal[-1] == rate
    if abs(res.fun) < 1e-10:
        return value, 0., 0., 0., exact.x.reshape(tuple(map(len, g)))
    p = res.x[:paths] / res.x[-1]
    cube = p.reshape(tuple(map(len, g)))
    x, y, z = g
    # Audit against direct conditional-moment sums, independent of the matrices.
    for axis, law in enumerate(mu):
        np.testing.assert_allclose(cube.sum(axis=tuple(i for i in range(3) if i != axis)),
                                   law, atol=2e-8, rtol=0)
    d0 = np.abs((cube.sum(axis=2) * (y[None, :] - x[:, None])).sum(axis=1)).sum()
    d1 = np.abs((cube * (z[None, :] - y[:, None])[None, :, :]).sum(axis=2)).sum()
    ratio = (f @ p - value) / (d0 + d1)
    np.testing.assert_allclose(ratio, -res.fun, atol=2e-7, rtol=0)
    return value, ratio, d0, d1, cube


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--grids", type=int, nargs="+", default=[2, 4, 8, 16])
    cli.add_argument("--certify", action="store_true",
                     help="check both LP optima with rational primal and dual certificates")
    cli.add_argument("--witness", action="store_true")
    args = cli.parse_args()
    print("model n strike exact_price max_ratio D0 D1")
    for n in args.grids:
        if n < 2 or n % 2:
            cli.error("grid denominators must be even and positive")
        for model in ("equal", "spread"):
            g, mu = grid_data(n, model)
            for k in (1/3, 1/2, 2/3):
                v, ratio, d0, d1, p = worst(g, mu, k, args.certify)
                print(f"{model:6} {n:2} {k:.4f} {v:.9f} {ratio:.9f} {d0:.6f} {d1:.6f}")
                if args.witness:
                    print([(tuple(map(int, ix)), str(F(float(p[tuple(ix)])).limit_denominator(10**7)))
                           for ix in np.argwhere(p > 1e-8)])
    # Companion note: a deterministic initial zero adds no drift and
    # changes the three-price average by a factor of 3/4 at strike zero.
    srw_grid = (np.array([-1, 1]), np.array([-2, 0, 2]), np.array([-3, -1, 1, 3]))
    srw_mu = (np.array([1, 1])/2, np.array([1, 2, 1])/4, np.array([1, 3, 3, 1])/8)
    v, ratio, _, _, _ = worst(srw_grid, srw_mu, 0, args.certify)
    assert rational(v)*F(3, 4) == F(3, 8) and rational(ratio)*F(3, 4) == F(1, 8)
    print("companion four-date binomial: exact price 3/8, sharp ratio 1/8")
