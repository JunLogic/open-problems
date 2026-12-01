"""Check the explicit law, witness bounds and classification by exact arithmetic."""
from fractions import Fraction
from itertools import product


def odds(n):
    return Fraction(1, 2**n)


def check_parameters():
    # Spot-check the formulas independently of the symbolic Lean identities.
    x_cap = total_cap = 1
    for n in range(32):
        x_litter = 2 ** (4 * n + 17)
        next_x_cap = x_litter * x_cap
        y_litter = 2 ** (2 * n + 16) * next_x_cap
        x_burst = odds(3 * n + 8)
        y_burst = odds(n + 9) / x_cap
        reset = odds(n + 9) / total_cap

        assert x_litter * odds(3 * (n + 1) + 8) == 2 ** (n + 6)
        assert y_litter * odds(n + 1 + 9) / next_x_cap == 2 ** (n + 6)
        assert x_cap * y_burst == total_cap * reset == odds(n + 9)
        assert 2**n * x_burst <= odds(n + 8)

        x_weights = (x_burst, (1 - x_burst) * Fraction(3, 4),
                     (1 - x_burst) * Fraction(1, 4))
        for weights in (x_weights, (y_burst, 1 - y_burst)):
            law = [weight * extra for weight in weights
                   for extra in (reset, 1 - reset)]
            assert len(law) <= 6 and sum(law) == 1 and min(law) > 0

        x_cap = next_x_cap
        total_cap *= x_litter + y_litter + 1


def check_witnesses():
    # The sums are for the full geometric tails.
    ordinary_budget = 2 * odds(8)
    continuation_budget = 2 * odds(6)
    suppression_budget = 2 * odds(9)
    binary_survival = Fraction(2, 3)
    survival_bounds = (
        binary_survival * (1 - ordinary_budget) * (1 - suppression_budget),
        odds(8) * (1 - continuation_budget) * (1 - suppression_budget)**2,
        odds(9) * (1 - continuation_budget) * (1 - suppression_budget),
        binary_survival,
    )
    assert all(0 < p < 1 for p in survival_bounds)
    for name, lower in zip(("ordinary X", "bursting X", "Y", "hub"), survival_bounds):
        print(f"{name} witness probability >= {lower}")

    # All truth assignments permitted by X-burst survival implying X survival.
    states = [(h, x, v, w) for h, x, v, w in product((0, 1), repeat=4)
              if v <= x]
    events = {
        tuple(bool(h or x_flag * x or even_flag * (v or w) or odd_flag * w)
              for h, x, v, w in states)
        for x_flag, even_flag, odd_flag in product((0, 1), repeat=3)
    }
    assert len(events) == 5
    assert (False,) * len(states) not in events

    # The witness rows distinguish all six columns, including the empty set.
    witnesses = ((0, 1, 0, 0), (0, 1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 0))
    rows = [(h or x or w, h or x, h or w, h or v or w, h, 0)
            for h, x, v, w in witnesses]
    assert len(set(zip(*rows))) == 6


if __name__ == "__main__":
    check_parameters()
    check_witnesses()
    print("Exact checks passed.")
