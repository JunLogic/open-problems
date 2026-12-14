"""Bound the FTW gain by a separate recurrence indexed by service completions."""
from fractions import Fraction as F

Q = F(24, 25)
M = 5  # largest population, including a deviation
N = 55


def truncated(p):
    states = [(i, j) for j in range(M, 0, -1) for i in range(1, j+1)]
    v = dict.fromkeys(states, F(0))
    for _ in range(N):
        u = {}
        for i, j in states:
            # Condition on an admitted arrival versus a service. Only
            # service consumes one unit of the remaining completion budget.
            a = F(1, 5) * (1 if j < 3 else p if j == 3 else 0)
            after = (1-Q) * (v[j, j] if i == 1 else v[i-1, j])
            if i > 1:
                after += Q * v[i-1, j-1]
            u[i, j] = (1 + after + (a * u[i, j+1] if a else 0)) / (1+a)
        v = u
    return [v[i, i] for i in range(1, M+1)]


def main():
    # The tag is served within M completions. Given survival, repeat.
    # The tail in expected completion count is at most this geometric sum.
    error = M / Q * (1-Q)**(N//M)
    rows = [truncated(p) for p in (0, F(1, 200), F(1, 100), 1)]
    for row in rows:
        assert all(l + error < h for l, h in zip(row, row[1:]))
    assert all(l[3] + error < h[3] for l, h in zip(rows, rows[1:]))
    gain = (rows[2][3] - rows[2][2]) - (rows[1][3] - rows[1][2])
    assert F(556405, 10**15) < gain - 2*error
    assert gain + 2*error < F(556415, 10**15)
    print(f'55-service truncation error per state <= {error}')
    print('5.56405e-10 < payoff gain < 5.56415e-10')


if __name__ == '__main__':
    main()
