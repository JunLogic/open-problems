"""Rational path-law checks. Run with stock Python 3."""
from collections import defaultdict
from fractions import Fraction as F


def check_law(p):
    assert sum(p.values()) == 1 and min(p.values()) >= 0
    n = len(next(iter(p)))
    marg = [defaultdict(F) for _ in range(n)]
    drift = [defaultdict(F) for _ in range(n - 1)]
    call = F(0)
    for path, mass in p.items():
        for t, s in enumerate(path):
            marg[t][s] += mass
            if t + 1 < n:
                drift[t][path[:t+1]] += mass * (path[t+1] - s)
        call += mass * max(0, sum(path) / n - F(1, 2))
    return marg, [sum(map(abs, d.values())) for d in drift], call


def compare(p, q):
    mp, drift, price = check_law(p)
    mq, exact, value = check_law(q)
    assert mp == mq and not any(exact)
    tv = sum(abs(p.get(k, 0) - q.get(k, 0)) for k in p.keys() | q.keys()) / 2
    return drift, (price-value)/sum(drift), tv


def repeated(eps, copies):
    p, q = {}, {}
    for x in (eps, 1-eps):
        for z in (F(0), F(1)):
            path = (x,) * 2 + (z,) * copies
            p[path] = F(z == (x > F(1, 2)), 2)
            q[path] = (x if z else 1-x) / 2
    return compare(p, q)


def reflected(n):
    p, q = defaultdict(F), defaultdict(F)
    for i in range(n+1):
        for direction in (-1, 1):
            j = min(n, max(0, i+direction))
            x, y = F(i, n), F(j, n)
            mid = min(y, 1-y)
            high = y - mid/2
            if y == F(1, 2):
                high += F(direction, n)
            for z, prob in zip((F(0), F(1, 2), F(1)), (1-mid-high, mid, high)):
                mass = prob / (2*(n+1))
                p[x, y, z] += mass
                q[y, y, z] += mass
    ds, _, tv = compare(p, q)
    cost = sum(m*abs(x-y) for (x, y, z), m in p.items())
    assert ds == [F(1, n*(n+1))]*2
    assert tv / sum(ds) == F(n*n, 2) and cost / sum(ds) == F(n, 2)
    print(f"n={n}: TV/R={tv/sum(ds)}, W1/R={cost/sum(ds)}, D0=D1={ds[0]}")


def fixed_prefix(n):
    t, h = F(1, 4), F(1, 4*n)
    p, q = defaultdict(F), defaultdict(F)
    for j in range(n+1):
        y = F(3, 8)+j*h
        x = F(3, 2)-2*y
        high = x-t*y
        for z, weight in ((F(0), 1-t-high), (F(1), high)):
            p[x, z, z] += weight/(n+1)
            q[x, z, z] += weight/(n+1)
        for sign in (-1, 1):
            k = max(0, min(n, j+sign))
            weight = t/(2*(n+1))
            p[x, y, F(3, 8)+k*h] += weight
            q[x, y, y] += weight
    ds, ratio, _ = compare(p, q)
    assert ds == [0, t*h/(n+1)] and ratio == F(n, 6)


if __name__ == "__main__":
    assert repeated(F(1, 4), 1)[1] == F(1, 6)
    for n in (4, 8, 16, 32):
        e = F(1, n)
        ds, ratio, _ = repeated(e, 2)
        assert ds == [0, e, 0] and ratio == (1-2*e)/4
        reflected(n)
        fixed_prefix(n)
    print("four dates, epsilon=1/8: price excess/R =", repeated(F(1, 8), 2)[1])
