"""Check FTW by exact elimination of the original uniformised equations (3.1)."""
from fractions import Fraction as F

def solve(m, lam, mu, q, p):
    # Include the additional deviation position even when it is unreachable.
    states = [(i, j) for j in range(1, m + 3) for i in range(1, j + 1)]
    rows = []
    for i, j in states:
        join = 1 if j < m else p if j == m else 0
        row = dict.fromkeys(states, F(0))
        row[i, j] += lam + mu
        row[i, j] -= lam * (1 - join)
        if join:
            row[i, j + 1] -= lam * join
        if i == 1:
            row[j, j] -= mu * (1 - q)
        else:
            row[i - 1, j - 1] -= mu * q
            row[i - 1, j] -= mu * (1 - q)
        rows.append([F(row[s]) for s in states] + [F(1)])

    a = [row.copy() for row in rows]
    for k in range(len(states)):
        pivot = a[k][k]
        assert pivot > 0
        a[k] = [t / pivot for t in a[k]]
        for i, row in enumerate(a):
            if i != k and row[k]:
                a[i] = [t - row[k] * u for t, u in zip(row, a[k])]
    values = [row[-1] for row in a]
    for row in rows:
        assert sum(t * v for t, v in zip(row, values)) == row[-1]
    return dict(zip(states, values))

def check(m, lam, mu, q, ps):
    rewards, payoffs = [], []
    for p in (F(0), *ps, F(1)):
        w = solve(m, lam, mu, q, p)
        r = w[m + 1, m + 1]
        z = r - w[m, m]
        assert all(w[i, i] < w[i + 1, i + 1] for i in range(1, m + 2))
        rewards.append(r)
        payoffs.append(z)
        print(f'm={m}, p={p}, R={r}, z={z} ({float(z):.14f})')
    assert all(x < y for x, y in zip(rewards, rewards[1:]))
    return payoffs[2] - payoffs[1]

if __name__ == '__main__':
    gain = check(3, F(1, 5), F(1), F(24, 25), (F(1, 200), F(1, 100)))
    assert gain > 0
    print(f'payoff increase = {gain} ({float(gain):.10g})')
